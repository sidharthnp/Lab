"""Permanent Local CSV Data Manager and Backup/Recovery Engine.

Makes `%LOCALAPPDATA%\\AmritaLabUtility\\Data\\` the primary, permanent
historical record for:
  - approved_utility_requests.csv  (keyed by `request_code`)
  - registered_students.csv        (keyed by `Amrita Email`, case-insensitive)

All writes are thread-locked, validated, backup-protected, and atomic via
temporary files + `os.replace()`. Existing non-empty CSV files are never
cleared, truncated, or overwritten by empty server responses.
"""

from __future__ import annotations

import csv
import hashlib
import io
import json
import os
import shutil
import threading
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any

IST_TZ = timezone(timedelta(hours=5, minutes=30))

APPROVED_CSV_COLUMNS: list[str] = [
    "request_code",
    "status",
    "approved_at",
    "created_at",
    "person_name",
    "roll_number",
    "mobile_number",
    "advisor_name",
    "department",
    "in_time",
    "purpose",
    "utility",
    "start_time",
    "schedule_when",
    "remarks",
    "technician_note",
    "filament_type",
    "filament_weight",
    "estimated_print_time",
    "technician_station",
    "advisor_station",
    "advisor_note",
]

STUDENT_CSV_COLUMNS: list[str] = [
    "Full Name",
    "Amrita Email",
    "Roll Number",
    "Mobile Number",
    "Registered Date",
    "Account Status",
    "Recovery PIN Configured",
    "Password",
    "Recovery Key / PIN",
    "Reset OTP / PIN",
    "Total Applications",
    "Approved",
    "Pending",
    "Rejected",
    "Applied Utilities",
    "Latest Request ID",
]


BOOKING_FIELDS: tuple[str, ...] = (
    "booking_id",
    "equipment_name",
    "slot_date",
    "start_time",
    "booked_by_username",
    "booked_by_name",
    "roll_number",
    "request_code",
    "status",
    "booked_at",
    "closed_at",
)


def default_permanent_base_dir() -> Path:
    """Return `%LOCALAPPDATA%\\AmritaLabUtility` on Windows, or `~/.local/share/AmritaLabUtility`."""
    if os.name == "nt":
        local_app = os.getenv("LOCALAPPDATA") or str(Path.home() / "AppData" / "Local")
        return (Path(local_app) / "AmritaLabUtility").resolve()
    xdg = os.getenv("XDG_DATA_HOME") or str(Path.home() / ".local" / "share")
    return (Path(xdg) / "AmritaLabUtility").resolve()


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class CsvDataManager:
    """Thread-safe, merge-safe CSV persistence and backup manager."""

    def __init__(
        self,
        data_dir: Path | None = None,
        backup_dir: Path | None = None,
        retention_days: int = 30,
    ) -> None:
        base_dir = default_permanent_base_dir()
        self.data_dir = Path(data_dir).resolve() if data_dir is not None else (base_dir / "Data")
        self.backup_dir = Path(backup_dir).resolve() if backup_dir is not None else (base_dir / "Backups")
        self.retention_days = max(30, int(retention_days))

        self.approved_csv_path = self.data_dir / "approved_utility_requests.csv"
        self.students_csv_path = self.data_dir / "registered_students.csv"
        self.bookings_json_path = self.data_dir / "equipment_bookings.json"
        self.lock = threading.RLock()
        self._last_auto_backup_day: str = ""
        self._last_backup_at: str = ""

        self.data_dir.mkdir(parents=True, exist_ok=True)
        self.backup_dir.mkdir(parents=True, exist_ok=True)
        self._refresh_last_backup_timestamp()

    def _now_str(self) -> str:
        return datetime.now(IST_TZ).strftime("%Y-%m-%d %H:%M:%S")

    def _refresh_last_backup_timestamp(self) -> None:
        try:
            manifests = sorted(self.backup_dir.glob("*/manifest.json"), reverse=True)
            if manifests:
                meta = json.loads(manifests[0].read_text(encoding="utf-8"))
                self._last_backup_at = str(meta.get("created_at", ""))
        except Exception:
            pass

    @staticmethod
    def _normalize_key(val: Any, case_insensitive: bool) -> str:
        text = str(val or "").strip()
        return text.lower() if case_insensitive else text

    @staticmethod
    def _validate_columns(headers: list[str], expected: list[str]) -> bool:
        header_set = {h.strip() for h in headers if h.strip()}
        return bool(expected and expected[0] in header_set and len(header_set) >= 2)

    def read_csv_records(
        self,
        csv_path: Path,
        expected_columns: list[str],
        key_column: str,
        case_insensitive: bool = False,
    ) -> list[dict[str, str]]:
        """Read and validate CSV records, deduplicating by `key_column`."""
        with self.lock:
            if not csv_path.exists() or not csv_path.is_file():
                return []
            try:
                raw_text = csv_path.read_text(encoding="utf-8-sig", errors="replace")
            except OSError:
                return []
            if not raw_text.strip():
                return []

            reader = csv.DictReader(io.StringIO(raw_text))
            if not reader.fieldnames or not self._validate_columns(list(reader.fieldnames), expected_columns):
                return []

            by_key: dict[str, dict[str, str]] = {}
            order: list[str] = []
            for row in reader:
                if not isinstance(row, dict):
                    continue
                cleaned = {col: str(row.get(col, "") or "") for col in expected_columns}
                k = self._normalize_key(cleaned.get(key_column, ""), case_insensitive)
                if not k:
                    continue
                if k not in by_key:
                    order.append(k)
                    by_key[k] = cleaned
                else:
                    merged = dict(by_key[k])
                    for col in expected_columns:
                        if cleaned[col]:
                            merged[col] = cleaned[col]
                    by_key[k] = merged
            return [by_key[k] for k in order]

    def serialize_records(self, fieldnames: list[str], rows: list[dict[str, Any]]) -> bytes:
        buf = io.StringIO(newline="")
        writer = csv.DictWriter(buf, fieldnames=fieldnames)
        writer.writeheader()
        for r in rows:
            writer.writerow({col: str(r.get(col, "") or "") for col in fieldnames})
        return buf.getvalue().encode("utf-8-sig")

    def _atomic_write_bytes(self, target_path: Path, payload: bytes) -> None:
        target_path.parent.mkdir(parents=True, exist_ok=True)
        tmp_path = target_path.with_suffix(f"{target_path.suffix}.tmp")
        tmp_path.write_bytes(payload)
        os.replace(str(tmp_path), str(target_path))

    def _maybe_daily_backup_before_write(self) -> None:
        today = datetime.now(IST_TZ).strftime("%Y-%m-%d")
        if self._last_auto_backup_day == today:
            return
        if self.approved_csv_path.exists() or self.students_csv_path.exists() or self.bookings_json_path.exists():
            self.create_backup(reason="daily")
            self._last_auto_backup_day = today

    def merge_and_write_records(
        self,
        csv_path: Path,
        expected_columns: list[str],
        key_column: str,
        incoming_rows: list[dict[str, Any]],
        case_insensitive: bool = False,
        preserve_non_empty_cols: tuple[str, ...] = (),
        allow_empty_write: bool = False,
        exclude_keys: set[str] | None = None,
    ) -> list[dict[str, str]]:
        """Merge incoming records into existing CSV without ever wiping historical data."""
        with self.lock:
            existing = self.read_csv_records(
                csv_path,
                expected_columns=expected_columns,
                key_column=key_column,
                case_insensitive=case_insensitive,
            )

            if not incoming_rows and existing and not allow_empty_write and not exclude_keys:
                return existing

            excluded_norm = {self._normalize_key(k, case_insensitive) for k in (exclude_keys or set()) if str(k).strip()}

            merged_map: dict[str, dict[str, str]] = {}
            order: list[str] = []
            changed = False
            for row in existing:
                k = self._normalize_key(row.get(key_column, ""), case_insensitive)
                if not k:
                    continue
                if k in excluded_norm:
                    changed = True
                    continue
                merged_map[k] = dict(row)
                order.append(k)

            for raw in incoming_rows:
                cleaned = {col: str(raw.get(col, "") or "") for col in expected_columns}
                k = self._normalize_key(cleaned.get(key_column, ""), case_insensitive)
                if not k:
                    continue
                if k not in merged_map:
                    merged_map[k] = cleaned
                    order.append(k)
                    changed = True
                else:
                    prev = merged_map[k]
                    updated = dict(prev)
                    for col in expected_columns:
                        new_val = cleaned[col]
                        old_val = prev.get(col, "")
                        if col in preserve_non_empty_cols and old_val:
                            continue
                        if new_val != old_val and (new_val or col not in preserve_non_empty_cols):
                            # Do not blank out an existing populated field with empty string
                            if new_val or not old_val:
                                updated[col] = new_val
                    if updated != prev:
                        merged_map[k] = updated
                        changed = True

            final_rows = [merged_map[k] for k in order]
            if not csv_path.exists() or changed:
                if existing and changed:
                    self._maybe_daily_backup_before_write()
                payload = self.serialize_records(expected_columns, final_rows)
                self._atomic_write_bytes(csv_path, payload)
            return final_rows

    def read_approved_requests(self) -> list[dict[str, str]]:
        return self.read_csv_records(
            self.approved_csv_path,
            expected_columns=APPROVED_CSV_COLUMNS,
            key_column="request_code",
            case_insensitive=False,
        )

    def read_registered_students(self) -> list[dict[str, str]]:
        return self.read_csv_records(
            self.students_csv_path,
            expected_columns=STUDENT_CSV_COLUMNS,
            key_column="Amrita Email",
            case_insensitive=True,
        )

    def merge_approved_requests(
        self,
        rows: list[dict[str, Any]],
        exclude_keys: set[str] | None = None,
    ) -> list[dict[str, str]]:
        return self.merge_and_write_records(
            self.approved_csv_path,
            expected_columns=APPROVED_CSV_COLUMNS,
            key_column="request_code",
            incoming_rows=rows,
            case_insensitive=False,
            preserve_non_empty_cols=("created_at", "person_name", "roll_number", "mobile_number"),
            allow_empty_write=False,
            exclude_keys=exclude_keys,
        )

    def merge_registered_students(
        self,
        rows: list[dict[str, Any]],
        exclude_keys: set[str] | None = None,
    ) -> list[dict[str, str]]:
        return self.merge_and_write_records(
            self.students_csv_path,
            expected_columns=STUDENT_CSV_COLUMNS,
            key_column="Amrita Email",
            incoming_rows=rows,
            case_insensitive=True,
            preserve_non_empty_cols=("Registered Date", "Full Name", "Roll Number"),
            allow_empty_write=False,
            exclude_keys=exclude_keys,
        )

    def append_or_update_approved_request(self, row: dict[str, Any]) -> list[dict[str, str]]:
        return self.merge_approved_requests([row])

    def append_or_update_student(self, row: dict[str, Any]) -> list[dict[str, str]]:
        return self.merge_registered_students([row])

    # ------------------------------------------------------------------
    # Permanent Equipment Bookings JSON Persistence
    # ------------------------------------------------------------------
    def _normalize_booking_dict(self, raw: Any) -> dict[str, str] | None:
        if not isinstance(raw, dict):
            return None
        bid = str(raw.get("booking_id", "") or "").strip()
        if not bid:
            return None
        cleaned = {col: str(raw.get(col, "") or "") for col in BOOKING_FIELDS}
        cleaned["booking_id"] = bid
        st = str(cleaned.get("status", "BOOKED") or "BOOKED").strip().upper()
        cleaned["status"] = "CLOSED" if st == "CLOSED" else "BOOKED"
        return cleaned

    def read_equipment_bookings(self, path: Path | None = None) -> list[dict[str, str]]:
        with self.lock:
            target = path if path is not None else self.bookings_json_path
            if not target.exists() or not target.is_file():
                return []
            try:
                raw_text = target.read_text(encoding="utf-8", errors="replace").strip()
                if not raw_text:
                    return []
                parsed = json.loads(raw_text)
            except Exception:
                return []
            items = parsed.get("bookings") if isinstance(parsed, dict) else parsed
            if not isinstance(items, list):
                return []
            by_id: dict[str, dict[str, str]] = {}
            order: list[str] = []
            for item in items:
                cleaned = self._normalize_booking_dict(item)
                if not cleaned:
                    continue
                bid = cleaned["booking_id"]
                if bid not in by_id:
                    order.append(bid)
                    by_id[bid] = cleaned
                else:
                    prev = by_id[bid]
                    merged = dict(prev)
                    for col in BOOKING_FIELDS:
                        if cleaned[col]:
                            merged[col] = cleaned[col]
                    if prev.get("status") == "CLOSED" or cleaned.get("status") == "CLOSED":
                        merged["status"] = "CLOSED"
                        merged["closed_at"] = cleaned.get("closed_at") or prev.get("closed_at") or ""
                    by_id[bid] = merged
            return [by_id[k] for k in order]

    def serialize_bookings(self, rows: list[dict[str, Any]]) -> bytes:
        cleaned_rows: list[dict[str, str]] = []
        for r in rows:
            c = self._normalize_booking_dict(r)
            if c:
                cleaned_rows.append(c)
        payload = {
            "version": 1,
            "updated_at": self._now_str(),
            "bookings": cleaned_rows,
        }
        return (json.dumps(payload, indent=2) + "\n").encode("utf-8")

    def merge_equipment_bookings(
        self,
        incoming_rows: list[dict[str, Any]],
        extra_read_path: Path | None = None,
    ) -> list[dict[str, str]]:
        """Merge booking records into equipment_bookings.json without wiping historical data."""
        with self.lock:
            existing = self.read_equipment_bookings(self.bookings_json_path)
            combined_incoming: list[dict[str, Any]] = []
            if extra_read_path is not None and extra_read_path.resolve() != self.bookings_json_path.resolve():
                combined_incoming.extend(self.read_equipment_bookings(extra_read_path))
            combined_incoming.extend(incoming_rows or [])

            if not combined_incoming and existing:
                if not self.bookings_json_path.exists():
                    self._atomic_write_bytes(self.bookings_json_path, self.serialize_bookings(existing))
                return existing

            merged_map: dict[str, dict[str, str]] = {}
            order: list[str] = []
            changed = False
            for row in existing:
                bid = row.get("booking_id", "").strip()
                if not bid:
                    continue
                merged_map[bid] = dict(row)
                order.append(bid)

            for raw in combined_incoming:
                cleaned = self._normalize_booking_dict(raw)
                if not cleaned:
                    continue
                bid = cleaned["booking_id"]
                if bid not in merged_map:
                    merged_map[bid] = cleaned
                    order.append(bid)
                    changed = True
                else:
                    prev = merged_map[bid]
                    updated = dict(prev)
                    for col in BOOKING_FIELDS:
                        if col in ("status", "closed_at"):
                            continue
                        new_val = cleaned[col]
                        old_val = prev.get(col, "")
                        if new_val and (not old_val or col == "equipment_name"):
                            updated[col] = new_val
                    # Monotonic status rule: CLOSED strictly dominates BOOKED so released equipment stays released
                    if prev.get("status") == "CLOSED" or cleaned.get("status") == "CLOSED":
                        updated["status"] = "CLOSED"
                        updated["closed_at"] = cleaned.get("closed_at") or prev.get("closed_at") or ""
                    else:
                        updated["status"] = "BOOKED"
                    if updated != prev:
                        merged_map[bid] = updated
                        changed = True

            final_rows = [merged_map[k] for k in order]
            if not self.bookings_json_path.exists() or changed:
                if existing and changed:
                    self._maybe_daily_backup_before_write()
                self._atomic_write_bytes(self.bookings_json_path, self.serialize_bookings(final_rows))
            return final_rows

    # ------------------------------------------------------------------
    # Backup & Controlled Restoration
    # ------------------------------------------------------------------
    def create_backup(self, reason: str = "manual") -> dict[str, Any]:
        """Create a checksum-verified timestamped backup of both CSV files and equipment_bookings.json."""
        with self.lock:
            ts_id = datetime.now(IST_TZ).strftime("%Y%m%d_%H%M%S_%f")[:19]
            safe_reason = "".join(ch for ch in reason if ch.isalnum() or ch in ("-", "_")) or "backup"
            backup_id = f"{ts_id}_{safe_reason}"
            target_dir = self.backup_dir / backup_id
            target_dir.mkdir(parents=True, exist_ok=True)

            files_meta: dict[str, dict[str, Any]] = {}
            for src_path in (self.approved_csv_path, self.students_csv_path, self.bookings_json_path):
                if src_path.exists() and src_path.is_file():
                    raw = src_path.read_bytes()
                    dest = target_dir / src_path.name
                    dest.write_bytes(raw)
                    # Verify written copy matches source checksum
                    if _sha256_bytes(dest.read_bytes()) != _sha256_bytes(raw):
                        raise IOError(f"Backup checksum verification failed for {src_path.name}")
                    files_meta[src_path.name] = {
                        "sha256": _sha256_bytes(raw),
                        "bytes": len(raw),
                    }

            all_bookings = self.read_equipment_bookings()
            manifest = {
                "backup_id": backup_id,
                "created_at": self._now_str(),
                "reason": safe_reason,
                "files": files_meta,
                "approved_count": len(self.read_approved_requests()),
                "student_count": len(self.read_registered_students()),
                "active_booking_count": sum(1 for b in all_bookings if str(b.get("status", "")).upper() == "BOOKED"),
            }
            (target_dir / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
            self._last_backup_at = manifest["created_at"]
            self._prune_old_backups()
            return manifest

    def _prune_old_backups(self) -> None:
        """Retain at least the last 30 daily backups (and all recent backups)."""
        try:
            dirs = sorted(
                (p for p in self.backup_dir.iterdir() if p.is_dir() and (p / "manifest.json").exists()),
                key=lambda p: p.name,
                reverse=True,
            )
            if len(dirs) <= self.retention_days:
                return
            kept_days: set[str] = set()
            for idx, d in enumerate(dirs):
                day_prefix = d.name[:8]
                if idx < self.retention_days or len(kept_days) < self.retention_days:
                    kept_days.add(day_prefix)
                    continue
                shutil.rmtree(d, ignore_errors=True)
        except Exception:
            pass

    def list_backups(self) -> list[dict[str, Any]]:
        with self.lock:
            out: list[dict[str, Any]] = []
            for d in sorted(self.backup_dir.iterdir(), key=lambda p: p.name, reverse=True):
                manifest_path = d / "manifest.json"
                if not d.is_dir() or not manifest_path.exists():
                    continue
                try:
                    out.append(json.loads(manifest_path.read_text(encoding="utf-8")))
                except Exception:
                    continue
            return out

    def verify_backup(self, backup_id: str) -> dict[str, Any]:
        safe_id = Path(backup_id).name
        target_dir = self.backup_dir / safe_id
        manifest_path = target_dir / "manifest.json"
        if not manifest_path.exists():
            raise ValueError(f"Backup '{safe_id}' not found.")
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        for fname, info in (manifest.get("files") or {}).items():
            fpath = target_dir / fname
            if not fpath.exists():
                raise ValueError(f"Backup file missing: {fname}")
            if _sha256_bytes(fpath.read_bytes()) != info.get("sha256"):
                raise ValueError(f"Backup integrity check failed for {fname}")
        return manifest

    def restore_backup(self, backup_id: str, confirm: bool = False) -> dict[str, Any]:
        if not confirm:
            raise ValueError("Explicit confirmation is required before restoring a CSV backup.")
        with self.lock:
            manifest = self.verify_backup(backup_id)
            safe_id = manifest["backup_id"]
            target_dir = self.backup_dir / safe_id

            # Safety snapshot before restoration
            if self.approved_csv_path.exists() or self.students_csv_path.exists() or self.bookings_json_path.exists():
                self.create_backup(reason="pre_restore")

            restored_files: list[str] = []
            app_bak = target_dir / "approved_utility_requests.csv"
            if app_bak.exists():
                rows = self.read_csv_records(app_bak, APPROVED_CSV_COLUMNS, "request_code", case_insensitive=False)
                self.merge_approved_requests(rows)
                restored_files.append("approved_utility_requests.csv")

            stu_bak = target_dir / "registered_students.csv"
            if stu_bak.exists():
                srows = self.read_csv_records(stu_bak, STUDENT_CSV_COLUMNS, "Amrita Email", case_insensitive=True)
                self.merge_registered_students(srows)
                restored_files.append("registered_students.csv")

            bk_bak = target_dir / "equipment_bookings.json"
            if bk_bak.exists():
                brows = self.read_equipment_bookings(bk_bak)
                self.merge_equipment_bookings(brows)
                restored_files.append("equipment_bookings.json")

            all_bookings = self.read_equipment_bookings()
            return {
                "restored_backup_id": safe_id,
                "restored_files": restored_files,
                "approved_count": len(self.read_approved_requests()),
                "student_count": len(self.read_registered_students()),
                "active_booking_count": sum(1 for b in all_bookings if str(b.get("status", "")).upper() == "BOOKED"),
            }

    def get_status(self) -> dict[str, Any]:
        with self.lock:
            all_bookings = self.read_equipment_bookings()
            return {
                "data_dir": str(self.data_dir),
                "backup_dir": str(self.backup_dir),
                "approved_csv_path": str(self.approved_csv_path),
                "students_csv_path": str(self.students_csv_path),
                "bookings_json_path": str(self.bookings_json_path),
                "approved_exists": self.approved_csv_path.exists(),
                "students_exists": self.students_csv_path.exists(),
                "bookings_exists": self.bookings_json_path.exists(),
                "approved_count": len(self.read_approved_requests()),
                "student_count": len(self.read_registered_students()),
                "active_booking_count": sum(1 for b in all_bookings if str(b.get("status", "")).upper() == "BOOKED"),
                "last_backup_at": self._last_backup_at,
                "backup_count": len(self.list_backups()),
            }
