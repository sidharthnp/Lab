"""Local CSV Synchronisation Agent for Windows Primary Data Host.

Runs on the Windows PC alongside LabUtilityDashboard.exe to keep the permanent
local CSV files (`%LOCALAPPDATA%\\AmritaLabUtility\\Data\\`) synchronized with the
online Render application over authenticated HTTPS, with:
- Automatic startup recovery push if the online server restarted empty
- Authenticated pull -> local atomic CSV merge -> acknowledgement (ACK)
- Exponential backoff retry on network / server disconnection
- Windows auto-start registry helper (HKCU Run key)
"""

from __future__ import annotations

import json
import os
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

from csv_data_manager import CsvDataManager

IST_TZ = timezone(timedelta(hours=5, minutes=30))
AUTOSTART_REG_NAME = "AmritaLabUtilitySync"


def is_windows_autostart_enabled() -> bool:
    if os.name != "nt":
        return False
    try:
        import winreg

        with winreg.OpenKey(
            winreg.HKEY_CURRENT_USER,
            r"Software\Microsoft\Windows\CurrentVersion\Run",
            0,
            winreg.KEY_READ,
        ) as key:
            val, _ = winreg.QueryValueEx(key, AUTOSTART_REG_NAME)
            return bool(str(val).strip())
    except Exception:
        return False


def set_windows_autostart(enabled: bool) -> bool:
    if os.name != "nt":
        return False
    import winreg

    key_path = r"Software\Microsoft\Windows\CurrentVersion\Run"
    with winreg.OpenKey(
        winreg.HKEY_CURRENT_USER,
        key_path,
        0,
        winreg.KEY_SET_VALUE,
    ) as key:
        if enabled:
            if getattr(sys, "frozen", False):
                cmd = f'"{Path(sys.executable).resolve()}" --sync-agent'
            else:
                app_py = Path(__file__).resolve().parent / "app.py"
                cmd = f'"{Path(sys.executable).resolve()}" "{app_py}" --sync-agent'
            winreg.SetValueEx(key, AUTOSTART_REG_NAME, 0, winreg.REG_SZ, cmd)
            return True
        try:
            winreg.DeleteValue(key, AUTOSTART_REG_NAME)
        except FileNotFoundError:
            pass
        return False


class LocalCsvSyncAgent:
    """Background HTTPS synchronisation agent linking Primary PC CSVs with Render."""

    def __init__(
        self,
        csv_manager: CsvDataManager,
        remote_url: str = "",
        auth_token: str = "",
        sync_secret: str = "",
        host_mode: str = "primary",
        poll_interval_sec: float = 15.0,
    ) -> None:
        self.csv_manager = csv_manager
        self.remote_url = remote_url.strip().rstrip("/")
        self.auth_token = auth_token.strip()
        self.sync_secret = sync_secret.strip()
        self.host_mode = host_mode if host_mode in ("primary", "secondary") else "primary"
        self.poll_interval_sec = max(5.0, float(poll_interval_sec))

        self.lock = threading.RLock()
        self.stop_event = threading.Event()
        self._thread: threading.Thread | None = None

        self.connected = False
        self.last_sync_at = ""
        self.last_error = ""
        self.pending_count = 0
        self.failed_count = 0
        self.backoff_seconds = 0.0
        self.remote_durable_queue = False
        self._recovery_pushed_for_boot_id = ""

    def configure(
        self,
        remote_url: str | None = None,
        auth_token: str | None = None,
        sync_secret: str | None = None,
        host_mode: str | None = None,
    ) -> None:
        with self.lock:
            if remote_url is not None:
                self.remote_url = remote_url.strip().rstrip("/")
            if auth_token is not None:
                self.auth_token = auth_token.strip()
            if sync_secret is not None:
                self.sync_secret = sync_secret.strip()
            if host_mode in ("primary", "secondary"):
                self.host_mode = host_mode

    def _now_str(self) -> str:
        return datetime.now(IST_TZ).strftime("%Y-%m-%d %H:%M:%S")

    def _http_json(self, method: str, path: str, payload: dict[str, Any] | None = None) -> tuple[int, dict[str, Any]]:
        url = f"{self.remote_url}{path}"
        headers: dict[str, str] = {"Accept": "application/json"}
        if self.auth_token:
            headers["X-Auth-Token"] = self.auth_token
            headers["Authorization"] = f"Bearer {self.auth_token}"
        if self.sync_secret:
            headers["X-Sync-Token"] = self.sync_secret
        body: bytes | None = None
        if payload is not None:
            body = json.dumps(payload).encode("utf-8")
            headers["Content-Type"] = "application/json"

        req = urllib.request.Request(url, data=body, headers=headers, method=method.upper())
        try:
            with urllib.request.urlopen(req, timeout=8.0) as resp:
                raw = resp.read().decode("utf-8", errors="replace")
                return int(resp.status), json.loads(raw) if raw else {}
        except urllib.error.HTTPError as exc:
            raw = exc.read().decode("utf-8", errors="replace")
            try:
                return int(exc.code), json.loads(raw) if raw else {}
            except Exception:
                return int(exc.code), {"ok": False, "error": raw or str(exc)}

    def sync_once(self) -> dict[str, Any]:
        """Run one full recovery + pull + local CSV write + ACK cycle."""
        with self.lock:
            if not self.remote_url or (not self.auth_token and not self.sync_secret):
                return self.get_status()
            host_mode = self.host_mode

        try:
            code, pull_res = self._http_json("GET", "/api/sync/pull")
            if code != 200 or not pull_res.get("ok"):
                raise RuntimeError(pull_res.get("error") or f"Sync pull failed (HTTP {code})")

            boot_id = str(pull_res.get("boot_id", "") or "")
            self.remote_durable_queue = bool(pull_res.get("durable_queue_configured", False))

            remote_students = list(pull_res.get("students") or [])
            remote_requests = list(pull_res.get("requests") or [])
            remote_bookings = list(pull_res.get("bookings") or [])
            pending_req_codes = set(pull_res.get("pending_request_codes") or [])
            pending_stu_emails = {str(e).strip().lower() for e in (pull_res.get("pending_student_emails") or [])}
            deleted_stu_emails = {str(e).strip().lower() for e in (pull_res.get("deleted_student_emails") or []) if str(e).strip()}

            # If Primary PC has historical records that the online server lacks (e.g. after Render restart),
            # push local CSV and equipment_bookings.json records back to the online server once per server boot.
            if host_mode == "primary" and (
                boot_id != self._recovery_pushed_for_boot_id
                or len(remote_requests) == 0
                or len(remote_students) == 0
                or len(remote_bookings) == 0
            ):
                local_reqs = self.csv_manager.read_approved_requests()
                local_stus = self.csv_manager.read_registered_students()
                local_bks = self.csv_manager.read_equipment_bookings()
                remote_req_codes = {str(r.get("request_code", "")).strip() for r in remote_requests}
                remote_stu_emails = {str(s.get("Amrita Email", "")).strip().lower() for s in remote_students}
                remote_bk_by_id = {
                    str(b.get("booking_id", "")).strip(): str(b.get("status", "")).strip().upper()
                    for b in remote_bookings
                    if str(b.get("booking_id", "")).strip()
                }

                missing_reqs = [r for r in local_reqs if r.get("request_code", "").strip() and r.get("request_code", "").strip() not in remote_req_codes]
                missing_stus = [
                    s for s in local_stus
                    if s.get("Amrita Email", "").strip().lower()
                    and s.get("Amrita Email", "").strip().lower() not in remote_stu_emails
                    and s.get("Amrita Email", "").strip().lower() not in deleted_stu_emails
                ]
                missing_bookings = [
                    b for b in local_bks
                    if b.get("booking_id", "").strip()
                    and (
                        b.get("booking_id", "").strip() not in remote_bk_by_id
                        or (
                            str(b.get("status", "")).strip().upper() == "CLOSED"
                            and remote_bk_by_id.get(b.get("booking_id", "").strip()) == "BOOKED"
                        )
                    )
                ]

                if missing_reqs or missing_stus or missing_bookings:
                    p_code, p_res = self._http_json(
                        "POST",
                        "/api/sync/push-recovery",
                        {"requests": missing_reqs, "students": missing_stus, "bookings": missing_bookings},
                    )
                    if p_code == 200 and p_res.get("ok"):
                        self._recovery_pushed_for_boot_id = boot_id
                else:
                    self._recovery_pushed_for_boot_id = boot_id

            # Write pulled records into authoritative local CSVs/JSON (Primary PC only; Secondary keeps read-only view)
            written_req_codes: list[str] = []
            written_stu_emails: list[str] = []
            if host_mode == "primary":
                if remote_requests:
                    self.csv_manager.merge_approved_requests(remote_requests)
                    written_req_codes = [
                        str(r.get("request_code", "")).strip()
                        for r in remote_requests
                        if str(r.get("request_code", "")).strip() in pending_req_codes
                    ]
                if remote_students or deleted_stu_emails:
                    self.csv_manager.merge_registered_students(remote_students, exclude_keys=deleted_stu_emails or None)
                    written_stu_emails = [
                        str(s.get("Amrita Email", "")).strip().lower()
                        for s in remote_students
                        if str(s.get("Amrita Email", "")).strip().lower() in pending_stu_emails
                    ]
                if remote_bookings:
                    self.csv_manager.merge_equipment_bookings(remote_bookings)

                # Only acknowledge AFTER atomic local CSV writes succeed
                if written_req_codes or written_stu_emails:
                    ack_code, ack_res = self._http_json(
                        "POST",
                        "/api/sync/ack",
                        {"request_codes": written_req_codes, "student_emails": written_stu_emails},
                    )
                    if ack_code != 200 or not ack_res.get("ok"):
                        raise RuntimeError(ack_res.get("error") or f"Sync ACK failed (HTTP {ack_code})")

            with self.lock:
                self.connected = True
                self.last_sync_at = self._now_str()
                self.last_error = ""
                self.pending_count = max(0, len(pending_req_codes) - len(written_req_codes)) + max(
                    0, len(pending_stu_emails) - len(written_stu_emails)
                )
                self.backoff_seconds = 0.0
            return self.get_status()
        except Exception as exc:
            with self.lock:
                self.connected = False
                self.failed_count += 1
                self.last_error = str(exc)
                self.backoff_seconds = min(300.0, max(5.0, (self.backoff_seconds or 2.5) * 2.0))
            return self.get_status()

    def start(self) -> None:
        with self.lock:
            if self._thread is not None and self._thread.is_alive():
                return
            self.stop_event.clear()
            self._thread = threading.Thread(target=self._run_loop, name="local-csv-sync-agent", daemon=True)
            self._thread.start()

    def stop(self) -> None:
        self.stop_event.set()

    def _run_loop(self) -> None:
        while not self.stop_event.is_set():
            self.sync_once()
            wait_sec = self.backoff_seconds if self.backoff_seconds > 0 else self.poll_interval_sec
            self.stop_event.wait(wait_sec)

    def get_status(self) -> dict[str, Any]:
        with self.lock:
            csv_st = self.csv_manager.get_status()
            return {
                "primary_storage": "Local CSV",
                "host_mode": self.host_mode,
                "remote_url": self.remote_url,
                "connected": self.connected,
                "last_sync_at": self.last_sync_at,
                "pending_count": self.pending_count,
                "failed_count": self.failed_count,
                "last_error": self.last_error,
                "backoff_seconds": self.backoff_seconds,
                "remote_durable_queue": self.remote_durable_queue,
                "autostart_enabled": is_windows_autostart_enabled(),
                **csv_st,
            }
