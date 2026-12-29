"""Lab Utility Permission & Same-WiFi Peer Dashboard Backend.

Single-binary-ready Python stdlib server providing:
- Login authentication (admin / admin123)
- Same-WiFi UDP peer discovery + localhost multi-instance discovery + manual IP connect
- Explicit Connection Request -> Accept peer handshake with shared pairing token
- Role-based workflow: Lab Technician -> Lab in Charge
- Automatic CSV persistence on the Lab Technician PC upon Lab in Charge approval
- Live CSV export from both Lab Technician and Lab in Charge dashboards
"""

from __future__ import annotations

import argparse
import concurrent.futures
import csv
import ctypes
import getpass
import hashlib
import hmac
import io
import json
import os
import re
import secrets
import shutil
import smtplib
import socket
import sqlite3
import ssl
import struct
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import webbrowser
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from email.message import EmailMessage
from email.utils import parsedate_to_datetime
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Iterator

from csv_data_manager import (
    APPROVED_CSV_COLUMNS,
    STUDENT_CSV_COLUMNS,
    CsvDataManager,
    default_permanent_base_dir,
)
from local_sync_agent import (
    LocalCsvSyncAgent,
    is_windows_autostart_enabled,
    set_windows_autostart,
)

try:
    import pg8000.dbapi as pg8000_dbapi
except Exception:
    pg8000_dbapi = None

APP_TITLE = "Lab Utility Permission Dashboard"
APP_VERSION = "1.0.0"
DEFAULT_HTTP_PORT = 8765
PORT_SCAN_RANGE = range(8765, 8773)
DEFAULT_DISCOVERY_PORT = 48765

ADMIN_USER = "admin"
ADMIN_PASS = "admin123"
ADVISOR_USER = "advisor"
ADVISOR_PASS = "advisor123"
DEFAULT_ACCOUNTS: tuple[tuple[str, str, str], ...] = (
    (ADMIN_USER, ADMIN_PASS, "technician"),
    (ADVISOR_USER, ADVISOR_PASS, "advisor"),
)
PBKDF2_ITERATIONS = 120_000
DEFAULT_STATIC_SUBDOMAIN = "amrita-lab-utility"
CLOUD_PORTAL_URL = "https://amrita-lab-utility.onrender.com"
DEFAULT_EQUIPMENTS_PATH = Path(r"C:\Users\HP\Desktop\ANTIGRAVITY\Equipments")
EQUIPMENT_MIME_TYPES: dict[str, str] = {
    ".png": "image/png",
    ".jpg": "image/jpeg",
    ".jpeg": "image/jpeg",
    ".webp": "image/webp",
    ".gif": "image/gif",
    ".avif": "image/avif",
}
START_TIME_OPTIONS: tuple[str, ...] = (
    "1 AM", "2 AM", "3 AM", "4 AM", "5 AM", "6 AM",
    "7 AM", "8 AM", "9 AM", "10 AM", "11 AM", "12 PM",
    "1 PM", "2 PM", "3 PM", "4 PM", "5 PM", "6 PM",
    "7 PM", "8 PM",
)
AMRITA_EMAIL_RE = re.compile(r"^[a-z0-9._%+\-]+@(?:cb\.students\.amrita\.edu|cb\.amrita\.edu)$")

CSV_COLUMNS = [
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

STUDENT_CSV_COLUMNS = [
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

ALL_REQUESTS_CSV_COLUMNS = [
    "Request ID",
    "Status",
    "Created At",
    "Decided At",
    "Person Name",
    "Roll Number",
    "Mobile Number",
    "Department",
    "Advisor Name",
    "Utility",
    "In Time",
    "Start Time",
    "Schedule",
    "Purpose",
    "Remarks",
    "Technician Note",
    "Filament Type",
    "Filament Weight",
    "Estimated Print Time",
    "Technician Station",
    "Advisor Station",
    "Advisor Note",
]


def _is_3d_printer_utility(name: str) -> bool:
    lower = str(name or "").strip().lower()
    return "bambu" in lower or "3d printer" in lower or "3d_printer" in lower


def resolve_paths(custom_data_dir: str | None = None, cloud_mode: bool = False) -> tuple[Path, Path, Path]:
    if getattr(sys, "frozen", False):
        exe_dir = Path(sys.executable).resolve().parent
        asset_dir = Path(getattr(sys, "_MEIPASS", exe_dir)).resolve()
    else:
        exe_dir = Path(__file__).resolve().parent
        asset_dir = exe_dir

    if custom_data_dir:
        data_dir = Path(custom_data_dir).resolve()
    elif os.getenv("LAB_DASH_DATA_DIR"):
        data_dir = Path(os.environ["LAB_DASH_DATA_DIR"]).resolve()
    elif cloud_mode:
        data_dir = (exe_dir / "data").resolve()
    else:
        data_dir = (default_permanent_base_dir() / "Data").resolve()
    return exe_dir, asset_dir, data_dir


IST_TZ = timezone(timedelta(hours=5, minutes=30))
_NET_TIME_LOCK = threading.Lock()
_NET_TIME_STATE: dict[str, Any] = {
    "utc_epoch": None,
    "mono": None,
    "last_attempt": 0.0,
    "inflight": False,
}
_REQ_TZ_LOCAL = threading.local()
_TIME_SYNC_URLS: tuple[str, ...] = (
    "https://www.google.com/generate_204",
    "https://cloudflare.com/cdn-cgi/trace",
    "https://www.microsoft.com/",
)


def _fetch_internet_utc_epoch() -> float | None:
    for url in _TIME_SYNC_URLS:
        try:
            req = urllib.request.Request(
                url,
                method="HEAD",
                headers={"User-Agent": "AIRLabDashboard/1.0"},
            )
            with urllib.request.urlopen(req, timeout=1.5) as resp:
                date_hdr = resp.headers.get("Date")
                if not date_hdr:
                    continue
                parsed_dt = parsedate_to_datetime(date_hdr)
                if parsed_dt.tzinfo is None:
                    parsed_dt = parsed_dt.replace(tzinfo=timezone.utc)
                return parsed_dt.astimezone(timezone.utc).timestamp()
        except Exception:
            continue
    return None


def schedule_internet_time_sync(force: bool = False) -> None:
    now_mono = time.monotonic()
    with _NET_TIME_LOCK:
        if _NET_TIME_STATE["inflight"]:
            return
        has_sync = _NET_TIME_STATE["utc_epoch"] is not None
        min_gap = 300.0 if has_sync else 30.0
        if not force and _NET_TIME_STATE["last_attempt"] > 0.0 and (now_mono - _NET_TIME_STATE["last_attempt"]) < min_gap:
            return
        _NET_TIME_STATE["inflight"] = True
        _NET_TIME_STATE["last_attempt"] = now_mono

    def _worker() -> None:
        epoch = _fetch_internet_utc_epoch()
        with _NET_TIME_LOCK:
            if epoch is not None:
                _NET_TIME_STATE["utc_epoch"] = epoch
                _NET_TIME_STATE["mono"] = time.monotonic()
            _NET_TIME_STATE["inflight"] = False

    threading.Thread(target=_worker, name="internet-time-sync", daemon=True).start()


def _parse_tz_offset_min(raw_val: Any) -> int | None:
    if raw_val is None:
        return None
    text = str(raw_val).strip()
    if not text:
        return None
    try:
        offset_min = int(float(text))
    except (TypeError, ValueError):
        return None
    if -840 <= offset_min <= 840:
        return offset_min
    return None


def now_dt(tz_offset_min: int | None = None) -> datetime:
    if tz_offset_min is None:
        tz_offset_min = getattr(_REQ_TZ_LOCAL, "offset_min", None)
    schedule_internet_time_sync(force=False)
    with _NET_TIME_LOCK:
        synced_epoch = _NET_TIME_STATE["utc_epoch"]
        synced_mono = _NET_TIME_STATE["mono"]

    if tz_offset_min is not None:
        target_tz: timezone | None = timezone(timedelta(minutes=-tz_offset_min))
    elif synced_epoch is not None or os.getenv("RENDER") or os.getenv("PORT"):
        target_tz = IST_TZ
    else:
        return datetime.now().astimezone()

    if synced_epoch is not None and synced_mono is not None:
        utc_epoch = float(synced_epoch) + (time.monotonic() - float(synced_mono))
    else:
        utc_epoch = time.time()
    return datetime.fromtimestamp(utc_epoch, tz=target_tz)


def now_str() -> str:
    return now_dt().strftime("%Y-%m-%d %H:%M:%S")


def _hash_password(password: str, salt_hex: str | None = None) -> tuple[str, str]:
    salt = bytes.fromhex(salt_hex) if salt_hex else secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, PBKDF2_ITERATIONS)
    return salt.hex(), digest.hex()


def _verify_password(password: str, salt_hex: str, expected_hash_hex: str) -> bool:
    _, computed = _hash_password(password, salt_hex)
    return secrets.compare_digest(computed, expected_hash_hex)


class OtpServiceUnavailableError(Exception):
    """Raised when email OTP delivery is not configured or the SMTP server fails."""


def _hash_otp(email: str, otp: str, salt_hex: str | None = None) -> str:
    salt = salt_hex or secrets.token_hex(16)
    digest = hashlib.sha256(f"{salt}:{email}:{otp}".encode("utf-8")).hexdigest()
    return f"{salt}:{digest}"


def _verify_otp(email: str, otp: str, stored_otp_hash: str) -> bool:
    if ":" not in stored_otp_hash:
        return False
    salt, expected_digest = stored_otp_hash.split(":", 1)
    _, computed = _hash_otp(email, otp, salt).split(":", 1)
    return secrets.compare_digest(computed, expected_digest)


def _hash_recovery_pin(pin: str, salt_hex: str | None = None) -> str:
    salt, digest = _hash_password(pin, salt_hex=salt_hex)
    return f"{salt}:{digest}"


def _verify_recovery_pin(pin: str, stored_pin_hash: str) -> bool:
    if not stored_pin_hash or ":" not in stored_pin_hash:
        return False
    salt_hex, expected_hash_hex = stored_pin_hash.split(":", 1)
    if not salt_hex or not expected_hash_hex:
        return False
    return _verify_password(pin, salt_hex, expected_hash_hex)


def _format_user_label(raw: str) -> str:
    cleaned = re.sub(r"[_.\-]+", " ", raw.strip())
    cleaned = re.sub(r"\s+", " ", cleaned).strip()
    if not cleaned:
        return ""
    # Preserve intentional uppercase/mixed-case (e.g. "HP", "Dr. Rao"); title-case all-lowercase names
    if cleaned.islower():
        return " ".join(part.capitalize() for part in cleaned.split(" "))
    return cleaned


def detect_os_user_display_name() -> str:
    """Return the logged-in OS user's proper display name (not the raw PC asset hostname)."""
    if os.name == "nt":
        try:
            buf = ctypes.create_unicode_buffer(256)
            size = ctypes.c_ulong(256)
            # NameDisplay = 3 (human-readable display name on domain / Microsoft accounts)
            if ctypes.windll.secur32.GetUserNameExW(3, buf, ctypes.byref(size)):
                val = buf.value.strip()
                if val:
                    return val[:60]
        except Exception:
            pass

    for candidate in (
        os.environ.get("USERNAME", ""),
        os.environ.get("USER", ""),
    ):
        formatted = _format_user_label(candidate)
        if formatted:
            return formatted[:60]

    try:
        formatted = _format_user_label(getpass.getuser())
        if formatted:
            return formatted[:60]
    except Exception:
        pass

    return socket.gethostname() or "Lab-User"


def detect_lan_ips() -> list[str]:
    ips: list[str] = []
    # Method 1: OS routing table lookup via UDP socket (no packets sent, works offline on Wi-Fi)
    for probe_target in ("10.255.255.255", "192.168.1.1", "8.8.8.8"):
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.settimeout(0.3)
                s.connect((probe_target, 1))
                ip = s.getsockname()[0]
                if ip and not ip.startswith("127.") and ip not in ips:
                    ips.append(ip)
        except OSError:
            pass

    # Method 2: Hostname interface enumeration
    try:
        _, _, host_ips = socket.gethostbyname_ex(socket.gethostname())
        for ip in host_ips:
            if ip and not ip.startswith("127.") and not ip.startswith("169.254.") and ip not in ips:
                ips.append(ip)
    except OSError:
        pass

    if not ips:
        ips.append("127.0.0.1")
    return ips


def http_json_request(
    method: str,
    url: str,
    payload: dict[str, Any] | None = None,
    headers: dict[str, str] | None = None,
    timeout: float = 3.5,
) -> tuple[int, dict[str, Any]]:
    req_headers = {"Accept": "application/json"}
    if headers:
        req_headers.update(headers)
    body_bytes: bytes | None = None
    if payload is not None:
        body_bytes = json.dumps(payload).encode("utf-8")
        req_headers["Content-Type"] = "application/json; charset=utf-8"

    req = urllib.request.Request(url, data=body_bytes, headers=req_headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            return resp.status, (json.loads(raw) if raw else {})
    except urllib.error.HTTPError as exc:
        raw = exc.read().decode("utf-8", errors="replace")
        try:
            parsed = json.loads(raw) if raw else {"error": str(exc)}
        except json.JSONDecodeError:
            parsed = {"error": raw or str(exc)}
        return exc.code, parsed


def determine_outbound_ip_for_target(target_ip: str, fallback_ip: str) -> str:
    if target_ip in ("127.0.0.1", "localhost"):
        return "127.0.0.1"
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((target_ip, 80))
            ip = s.getsockname()[0]
            if ip:
                return ip
    except OSError:
        pass
    return fallback_ip


def normalize_connect_key(raw: str) -> str:
    return "".join(ch for ch in str(raw or "").strip() if ch.isdigit())


def format_connect_key(key: str) -> str:
    clean = normalize_connect_key(key)
    if len(clean) == 9:
        return f"{clean[0:3]} {clean[3:6]} {clean[6:9]}"
    return clean


def _peer_base_url(peer: dict[str, Any]) -> str:
    base = str(peer.get("peer_url", "")).strip().rstrip("/")
    if base.startswith("http://") or base.startswith("https://"):
        return base
    return f"http://{peer['ip']}:{peer['port']}"


class KeyRendezvousClient:
    """Zero-account encrypted rendezvous directory for 9-digit Connect Keys (pure stdlib).

    Uses ntfy.sh HTTPS (port 443, firewall-friendly) with public MQTT retained fallback.
    """

    MQTT_BROKERS: tuple[tuple[str, int], ...] = (
        ("broker.emqx.io", 1883),
        ("broker.hivemq.com", 1883),
    )

    @staticmethod
    def topic_for_key(connect_key: str) -> str:
        clean = normalize_connect_key(connect_key)
        digest = hashlib.sha256(f"LABDASH-TOPIC-V1:{clean}".encode("utf-8")).hexdigest()[:24]
        return f"labdash_v1_{digest}"

    @staticmethod
    def _derive_keys(connect_key: str) -> tuple[bytes, bytes]:
        clean = normalize_connect_key(connect_key)
        enc_key = hashlib.sha256(f"LABDASH-ENC-V1:{clean}".encode("utf-8")).digest()
        mac_key = hashlib.sha256(f"LABDASH-MAC-V1:{clean}".encode("utf-8")).digest()
        return enc_key, mac_key

    @classmethod
    def _keystream(cls, enc_key: bytes, nonce: bytes, length: int) -> bytes:
        out = bytearray()
        counter = 0
        while len(out) < length:
            out.extend(hashlib.sha256(enc_key + nonce + struct.pack("!I", counter)).digest())
            counter += 1
        return bytes(out[:length])

    @classmethod
    def encrypt_record(cls, connect_key: str, record: dict[str, Any]) -> bytes:
        pt = json.dumps(record, separators=(",", ":")).encode("utf-8")
        enc_key, mac_key = cls._derive_keys(connect_key)
        nonce = secrets.token_bytes(16)
        ks = cls._keystream(enc_key, nonce, len(pt))
        ct = bytes(a ^ b for a, b in zip(pt, ks))
        tag = hmac.new(mac_key, nonce + ct, hashlib.sha256).digest()
        return nonce + tag + ct

    @classmethod
    def decrypt_record(cls, connect_key: str, data: bytes) -> dict[str, Any] | None:
        if len(data) <= 48:
            return None
        nonce, tag, ct = data[:16], data[16:48], data[48:]
        enc_key, mac_key = cls._derive_keys(connect_key)
        expected = hmac.new(mac_key, nonce + ct, hashlib.sha256).digest()
        if not hmac.compare_digest(tag, expected):
            return None
        ks = cls._keystream(enc_key, nonce, len(ct))
        pt = bytes(a ^ b for a, b in zip(ct, ks))
        try:
            obj = json.loads(pt.decode("utf-8"))
            return obj if isinstance(obj, dict) else None
        except Exception:
            return None

    @staticmethod
    def _encode_var_int(x: int) -> bytes:
        out = bytearray()
        while True:
            b = x % 128
            x //= 128
            if x > 0:
                b |= 0x80
            out.append(b)
            if x == 0:
                break
        return bytes(out)

    @staticmethod
    def _mqtt_str(b: bytes) -> bytes:
        return struct.pack("!H", len(b)) + b

    @classmethod
    def _mqtt_connect_pkt(cls) -> bytes:
        cid = f"ld_{secrets.token_hex(5)}".encode("ascii")
        body = cls._mqtt_str(b"MQTT") + bytes([4, 0x02]) + struct.pack("!H", 30) + cls._mqtt_str(cid)
        return bytes([0x10]) + cls._encode_var_int(len(body)) + body

    @classmethod
    def _mqtt_publish_retain_pkt(cls, topic: str, payload: bytes) -> bytes:
        body = cls._mqtt_str(topic.encode("utf-8")) + payload
        return bytes([0x31]) + cls._encode_var_int(len(body)) + body

    @classmethod
    def _mqtt_subscribe_pkt(cls, topic: str) -> bytes:
        body = struct.pack("!H", 1) + cls._mqtt_str(topic.encode("utf-8")) + bytes([0])
        return bytes([0x82]) + cls._encode_var_int(len(body)) + body

    @staticmethod
    def _mqtt_read_packet(sock: socket.socket) -> tuple[int, bytes] | None:
        hdr = sock.recv(1)
        if not hdr:
            return None
        mult = 1
        rem_len = 0
        for _ in range(4):
            b_arr = sock.recv(1)
            if not b_arr:
                return None
            b = b_arr[0]
            rem_len += (b & 0x7F) * mult
            mult *= 128
            if not (b & 0x80):
                break
        if rem_len > 65536:
            return None
        buf = bytearray()
        while len(buf) < rem_len:
            chunk = sock.recv(rem_len - len(buf))
            if not chunk:
                return None
            buf.extend(chunk)
        return hdr[0], bytes(buf)

    @classmethod
    def publish(cls, connect_key: str, record: dict[str, Any]) -> bool:
        clean = normalize_connect_key(connect_key)
        if not clean:
            return False
        payload = cls.encrypt_record(clean, record)
        topic = cls.topic_for_key(clean)
        any_ok = False

        # 1. Primary: ntfy.sh over HTTPS (port 443)
        try:
            req = urllib.request.Request(
                f"https://ntfy.sh/{topic}",
                data=payload.hex().encode("ascii"),
                headers={"Content-Type": "text/plain"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=4.0) as resp:
                if 200 <= resp.status < 300:
                    any_ok = True
        except Exception:
            pass

        # 2. Fallback: public MQTT retained topic
        mqtt_topic = f"labdash/v1/{topic}"
        for host, port in cls.MQTT_BROKERS:
            try:
                with socket.create_connection((host, port), timeout=2.0) as s:
                    s.settimeout(2.0)
                    s.sendall(cls._mqtt_connect_pkt())
                    connack = cls._mqtt_read_packet(s)
                    if connack and (connack[0] & 0xF0) == 0x20 and len(connack[1]) >= 2 and connack[1][1] == 0:
                        s.sendall(cls._mqtt_publish_retain_pkt(mqtt_topic, payload))
                        s.sendall(b"\xe0\x00")
                        any_ok = True
                        break
            except OSError:
                continue
        return any_ok

    @classmethod
    def lookup(cls, connect_key: str) -> dict[str, Any] | None:
        clean = normalize_connect_key(connect_key)
        if not clean:
            return None
        topic = cls.topic_for_key(clean)
        best: dict[str, Any] | None = None

        # 1. Primary: ntfy.sh HTTPS poll
        try:
            req = urllib.request.Request(
                f"https://ntfy.sh/{topic}/json?poll=1&since=6h",
                headers={"Accept": "application/x-ndjson"},
                method="GET",
            )
            with urllib.request.urlopen(req, timeout=4.5) as resp:
                raw = resp.read().decode("utf-8", errors="ignore")
            for line in raw.splitlines():
                line = line.strip()
                if not line:
                    continue
                try:
                    msg = json.loads(line)
                    hex_msg = str(msg.get("message", "")).strip()
                    if not hex_msg:
                        continue
                    rec = cls.decrypt_record(clean, bytes.fromhex(hex_msg))
                    if rec and rec.get("tunnel_url"):
                        if best is None or float(rec.get("ts", 0)) >= float(best.get("ts", 0)):
                            best = rec
                except Exception:
                    continue
        except Exception:
            pass

        if best:
            return best

        # 2. Fallback: public MQTT retained lookup
        mqtt_topic = f"labdash/v1/{topic}"
        for host, port in cls.MQTT_BROKERS:
            try:
                with socket.create_connection((host, port), timeout=2.0) as s:
                    s.settimeout(2.5)
                    s.sendall(cls._mqtt_connect_pkt())
                    connack = cls._mqtt_read_packet(s)
                    if not (connack and (connack[0] & 0xF0) == 0x20):
                        continue
                    s.sendall(cls._mqtt_subscribe_pkt(mqtt_topic))
                    for _ in range(3):
                        pkt = cls._mqtt_read_packet(s)
                        if not pkt:
                            break
                        hdr, body = pkt
                        if (hdr & 0xF0) == 0x30 and len(body) >= 2:
                            tlen = struct.unpack("!H", body[:2])[0]
                            payload = body[2 + tlen :]
                            rec = cls.decrypt_record(clean, payload)
                            if rec and rec.get("tunnel_url"):
                                return rec
            except OSError:
                continue
        return None


class PublicTunnelManager:
    """Zero-account public HTTPS reverse tunnel manager (localhost.run / serveo / cloudflared)."""

    # Match ONLY actual live tunnel endpoints (never admin.localhost.run or docs URLs)
    URL_RE = re.compile(
        r"https://[A-Za-z0-9.\-]+\.(?:lhr\.life|serveo\.net|serveousercontent\.com|trycloudflare\.com)"
    )

    def __init__(self) -> None:
        self._lock = threading.RLock()
        self._proc: subprocess.Popen[str] | None = None
        self._url: str = ""
        self._provider: str = ""
        self._status: str = "stopped"  # stopped | starting | running | error
        self._error: str = ""
        self._desired_active: bool = False
        self._local_port: int = 0
        self._static_subdomain: str = DEFAULT_STATIC_SUBDOMAIN
        self._on_url_change: Any = None
        self._watchdog_started: bool = False

    def set_static_subdomain(self, subdomain: str) -> str:
        clean = re.sub(r"[^a-z0-9\-]", "", subdomain.strip().lower())[:40]
        with self._lock:
            self._static_subdomain = clean or DEFAULT_STATIC_SUBDOMAIN
            return self._static_subdomain

    def set_on_url_change(self, callback: Any) -> None:
        with self._lock:
            self._on_url_change = callback

    def _ensure_watchdog(self) -> None:
        with self._lock:
            if self._watchdog_started:
                return
            self._watchdog_started = True
        threading.Thread(target=self._watchdog_loop, daemon=True, name="tunnel-watchdog").start()

    def _watchdog_loop(self) -> None:
        last_ping = 0.0
        while True:
            time.sleep(5.0)
            with self._lock:
                desired = self._desired_active
                proc = self._proc
                url = self._url
                port = self._local_port
                cb = self._on_url_change

            if not desired or port <= 0:
                continue

            # If ssh process exited unexpectedly, automatically reconnect
            if proc is None or proc.poll() is not None:
                st = self._start_once(port)
                if st.get("active") and cb:
                    try:
                        cb()
                    except Exception:
                        pass
                last_ping = time.time()
                continue

            # Periodic lightweight HTTP keepalive through the tunnel to prevent idle "no tunnel" timeout
            now_ts = time.time()
            if url and (now_ts - last_ping) >= 45.0:
                last_ping = now_ts
                try:
                    req = urllib.request.Request(
                        f"{url.rstrip('/')}/api/peer/hello",
                        headers={"User-Agent": "LabDashboardKeepalive/1.0"},
                        method="GET",
                    )
                    with urllib.request.urlopen(req, timeout=8.0) as resp:
                        resp.read(64)
                except Exception:
                    pass

    def status(self) -> dict[str, Any]:
        with self._lock:
            if self._proc and self._proc.poll() is not None and self._status == "running":
                self._status = "stopped"
                self._url = ""
            return {
                "active": self._status == "running" and bool(self._url),
                "status": self._status,
                "url": self._url,
                "provider": self._provider,
                "subdomain": self._static_subdomain,
                "error": self._error,
            }

    def stop(self) -> dict[str, Any]:
        with self._lock:
            self._desired_active = False
            proc = self._proc
            self._proc = None
            self._url = ""
            self._provider = ""
            self._status = "stopped"
            self._error = ""
        if proc is not None:
            try:
                proc.terminate()
                proc.wait(timeout=2.5)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
        return self.status()

    def _build_candidates(self, local_port: int) -> list[tuple[str, list[str]]]:
        candidates: list[tuple[str, list[str]]] = []
        cf = shutil.which("cloudflared")
        if cf:
            candidates.append(
                ("Cloudflare Quick Tunnel", [cf, "tunnel", "--no-autoupdate", "--url", f"http://127.0.0.1:{local_port}"])
            )
        ssh_bin = shutil.which("ssh") or (
            r"C:\Windows\System32\OpenSSH\ssh.exe" if os.name == "nt" and Path(r"C:\Windows\System32\OpenSSH\ssh.exe").exists() else None
        )
        if ssh_bin:
            null_dev = "NUL" if os.name == "nt" else "/dev/null"
            common_base = [
                ssh_bin,
                "-o", "StrictHostKeyChecking=no",
                "-o", f"UserKnownHostsFile={null_dev}",
                "-o", "ServerAliveInterval=15",
                "-o", "ServerAliveCountMax=3",
                "-o", "ConnectTimeout=10",
                "-o", "ExitOnForwardFailure=yes",
                "-T",
            ]
            sub = self._static_subdomain or DEFAULT_STATIC_SUBDOMAIN
            # 1. Primary: localhost.run (proven reliable TLS across campus/ISP networks; stays live across logouts)
            candidates.append(
                ("localhost.run", [*common_base, "-R", f"80:127.0.0.1:{local_port}", "nokey@localhost.run"])
            )
            # 2. Fallback: serveo.net named subdomain
            candidates.append(
                (f"serveo.net ({sub})", [*common_base, "-R", f"{sub}:80:127.0.0.1:{local_port}", "serveo.net"])
            )
        return candidates

    def start(self, local_port: int, wait_seconds: float = 12.0) -> dict[str, Any]:
        with self._lock:
            self._desired_active = True
            self._local_port = local_port
            if self._proc and self._proc.poll() is None and self._url:
                return self.status()
        self._ensure_watchdog()
        return self._start_once(local_port, wait_seconds=wait_seconds)

    def _start_once(self, local_port: int, wait_seconds: float = 12.0) -> dict[str, Any]:
        with self._lock:
            old_proc = self._proc
            self._proc = None
            self._url = ""
            self._provider = ""
            self._error = ""
        if old_proc is not None:
            try:
                old_proc.terminate()
                old_proc.wait(timeout=2.0)
            except Exception:
                try:
                    old_proc.kill()
                except Exception:
                    pass

        candidates = self._build_candidates(local_port)
        if not candidates:
            with self._lock:
                self._status = "error"
                self._error = "Neither OpenSSH (ssh.exe) nor cloudflared was found on this PC."
            return self.status()

        last_err = "Unable to establish a public HTTPS tunnel. Check internet connectivity."
        for provider, cmd in candidates:
            found_ev = threading.Event()
            holder: dict[str, str] = {"url": "", "err": ""}
            kwargs: dict[str, Any] = {
                "stdout": subprocess.PIPE,
                "stderr": subprocess.STDOUT,
                "stdin": subprocess.PIPE,
                "text": True,
                "bufsize": 1,
            }
            if os.name == "nt":
                kwargs["creationflags"] = getattr(subprocess, "CREATE_NO_WINDOW", 0x08000000)

            try:
                proc = subprocess.Popen(cmd, **kwargs)
            except Exception as exc:
                last_err = f"{provider}: {exc}"
                continue

            with self._lock:
                self._proc = proc
                self._provider = provider
                self._status = "starting"
                self._error = ""

            def _reader(p: subprocess.Popen[str], ev: threading.Event, h: dict[str, str]) -> None:
                try:
                    assert p.stdout is not None
                    for raw_line in p.stdout:
                        line = raw_line.strip()
                        if not line:
                            continue
                        m = self.URL_RE.search(line)
                        if m and not h["url"]:
                            h["url"] = m.group(0)
                            with self._lock:
                                if self._proc is p:
                                    self._url = h["url"]
                                    self._status = "running"
                                    self._error = ""
                            ev.set()
                except Exception as exc:
                    h["err"] = str(exc)
                finally:
                    ev.set()

            threading.Thread(target=_reader, args=(proc, found_ev, holder), daemon=True).start()
            found_ev.wait(timeout=wait_seconds)

            if holder["url"] and proc.poll() is None:
                # Live HTTPS reachability check: reject providers whose TLS is reset/blocked by the network
                probe_ok = False
                for _ in range(2):
                    try:
                        req = urllib.request.Request(
                            f"{holder['url'].rstrip('/')}/api/peer/hello",
                            headers={"User-Agent": "LabDashboardProbe/1.0"},
                            method="GET",
                        )
                        with urllib.request.urlopen(req, timeout=5.0) as resp:
                            if resp.status == 200:
                                probe_ok = True
                                break
                    except Exception:
                        time.sleep(0.6)
                if probe_ok:
                    return self.status()
                holder["err"] = f"{provider} tunnel URL ({holder['url']}) failed live HTTPS reachability check."

            # Failed with this provider; clean up and try next
            last_err = holder["err"] or f"{provider} did not return a public HTTPS URL within {int(wait_seconds)}s."
            try:
                proc.terminate()
                proc.wait(timeout=1.5)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
            with self._lock:
                if self._proc is proc:
                    self._proc = None

        with self._lock:
            self._status = "error"
            self._url = ""
            self._provider = ""
            self._error = last_err
        return self.status()


class _CloudPostgresStore:
    """Persists full SQLite database snapshots in PostgreSQL when DATABASE_URL is set."""

    def __init__(self, database_url: str) -> None:
        self.database_url = database_url.strip()
        self.lock = threading.Lock()
        self._table_ready = False

    def _connect(self):
        if pg8000_dbapi is None or not self.database_url:
            return None
        parsed = urllib.parse.urlsplit(self.database_url)
        user = urllib.parse.unquote(parsed.username or "")
        password = urllib.parse.unquote(parsed.password or "")
        host = parsed.hostname or "localhost"
        port = int(parsed.port or 5432)
        database = (parsed.path or "/").lstrip("/") or "postgres"
        qs = urllib.parse.parse_qs(parsed.query)
        ssl_mode = (qs.get("sslmode", [""])[0] or "").lower()
        need_ssl = ssl_mode in ("require", "verify-ca", "verify-full") or host.endswith(".render.com")
        ssl_ctx = ssl.create_default_context() if need_ssl else None
        try:
            return pg8000_dbapi.connect(
                user=user,
                password=password,
                host=host,
                port=port,
                database=database,
                ssl_context=ssl_ctx,
                timeout=12,
            )
        except Exception:
            if ssl_ctx is None:
                return pg8000_dbapi.connect(
                    user=user,
                    password=password,
                    host=host,
                    port=port,
                    database=database,
                    ssl_context=ssl.create_default_context(),
                    timeout=12,
                )
            raise

    def _ensure_table(self, conn: Any) -> None:
        if self._table_ready:
            return
        cur = conn.cursor()
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS airlab_db_snapshots (
                id INTEGER PRIMARY KEY,
                db_bytes BYTEA NOT NULL,
                updated_at TEXT NOT NULL
            )
            """
        )
        conn.commit()
        self._table_ready = True

    def restore_to(self, db_path: Path) -> bool:
        if pg8000_dbapi is None or not self.database_url:
            return False
        with self.lock:
            conn = None
            try:
                conn = self._connect()
                if conn is None:
                    return False
                self._ensure_table(conn)
                cur = conn.cursor()
                cur.execute("SELECT db_bytes FROM airlab_db_snapshots WHERE id = 1")
                row = cur.fetchone()
                if not row or not row[0]:
                    return False
                raw_bytes = bytes(row[0])
                if len(raw_bytes) < 100:
                    return False
                db_path.parent.mkdir(parents=True, exist_ok=True)
                tmp_path = db_path.with_suffix(".pgrestore.tmp")
                tmp_path.write_bytes(raw_bytes)
                tmp_path.replace(db_path)
                return True
            except Exception:
                return False
            finally:
                if conn is not None:
                    try:
                        conn.close()
                    except Exception:
                        pass

    def save_from(self, db_path: Path) -> bool:
        if pg8000_dbapi is None or not self.database_url or not db_path.exists():
            return False
        with self.lock:
            tmp_file = None
            pg_conn = None
            try:
                with tempfile.NamedTemporaryFile(prefix="airlab_pg_bak_", suffix=".db", delete=False) as tf:
                    tmp_file = Path(tf.name)
                src_conn = sqlite3.connect(str(db_path), timeout=30.0)
                dst_conn = sqlite3.connect(str(tmp_file), timeout=30.0)
                try:
                    src_conn.backup(dst_conn)
                    dst_conn.commit()
                finally:
                    dst_conn.close()
                    src_conn.close()

                raw_bytes = tmp_file.read_bytes()
                pg_conn = self._connect()
                if pg_conn is None:
                    return False
                self._ensure_table(pg_conn)
                cur = pg_conn.cursor()
                cur.execute(
                    """
                    INSERT INTO airlab_db_snapshots (id, db_bytes, updated_at)
                    VALUES (1, %s, %s)
                    ON CONFLICT (id) DO UPDATE
                    SET db_bytes = EXCLUDED.db_bytes, updated_at = EXCLUDED.updated_at
                    """,
                    (raw_bytes, now_str()),
                )
                pg_conn.commit()
                return True
            except Exception:
                return False
            finally:
                if pg_conn is not None:
                    try:
                        pg_conn.close()
                    except Exception:
                        pass
                if tmp_file is not None:
                    try:
                        tmp_file.unlink(missing_ok=True)
                    except Exception:
                        pass


class LabDashboardNode:
    """Core state, SQLite storage, CSV engine, and Wi-Fi peer manager."""

    def __init__(
        self,
        asset_dir: Path,
        data_dir: Path,
        http_port: int,
        discovery_port: int = DEFAULT_DISCOVERY_PORT,
        initial_role: str | None = None,
        initial_station_name: str | None = None,
        equipment_dir: str | None = None,
        auto_start_tunnel: bool = False,
        cloud_mode: bool = False,
        csv_path: Path | None = None,
    ) -> None:
        self.asset_dir = asset_dir
        self.data_dir = data_dir
        self.data_dir.mkdir(parents=True, exist_ok=True)
        self.boot_id = uuid.uuid4().hex[:12]
        self._last_cloud_ack_at: str = ""
        self.db_path = self.data_dir / "lab_dashboard.db"
        self.csv_path = Path(csv_path) if csv_path is not None else (self.data_dir / "approved_utility_requests.csv")
        self.default_csv_dir = self.csv_path.parent
        backup_dir = (
            (self.data_dir.parent / "Backups")
            if self.data_dir.name.lower() == "data"
            else (self.data_dir / "Backups")
        )
        self.csv_manager = CsvDataManager(data_dir=self.csv_path.parent, backup_dir=backup_dir)
        self.index_html_path = self.asset_dir / "index.html"
        self.equipment_dir = self._resolve_equipment_dir(equipment_dir)
        self.cloud_mode = bool(cloud_mode)
        self.auto_start_tunnel = False if self.cloud_mode else auto_start_tunnel

        self.http_port = http_port
        self.discovery_port = discovery_port
        self.lock = threading.RLock()
        self.csv_lock = threading.Lock()
        self.stop_event = threading.Event()

        self.sessions: dict[str, dict[str, str]] = {}
        self.discovered_peers: dict[str, dict[str, Any]] = {}
        self.last_network_scan: dict[str, Any] | None = None
        self.incoming_requests: dict[str, dict[str, Any]] = {}
        self.outgoing_request: dict[str, Any] | None = None
        self.connected_peer: dict[str, Any] | None = None
        self.tunnel = PublicTunnelManager()
        self.tunnel.set_on_url_change(lambda: self._publish_connect_key_record(force=True))

        db_url = (os.getenv("DATABASE_URL") or "").strip()
        self._pg_store: _CloudPostgresStore | None = (
            _CloudPostgresStore(db_url) if (db_url and pg8000_dbapi is not None) else None
        )
        self._pg_restoring = False
        if self._pg_store is not None:
            self._pg_restoring = True
            try:
                self._pg_store.restore_to(self.db_path)
            finally:
                self._pg_restoring = False

        self._init_db()
        self._recover_from_permanent_csvs()
        schedule_internet_time_sync(force=True)
        host_mode = self._get_or_create_setting("host_mode", lambda: "primary")
        self.sync_agent = LocalCsvSyncAgent(
            csv_manager=self.csv_manager,
            remote_url=os.getenv("LAB_DASH_CLOUD_URL", CLOUD_PORTAL_URL) if not self.cloud_mode else "",
            sync_secret=os.getenv("LAB_SYNC_SECRET", ""),
            host_mode=host_mode,
        )
        saved_sub = self._get_or_create_setting("static_tunnel_subdomain", lambda: DEFAULT_STATIC_SUBDOMAIN)
        self.tunnel.set_static_subdomain(saved_sub)
        self.instance_id = self._get_or_create_setting("instance_id", lambda: uuid.uuid4().hex[:12])
        self.connect_key = self._get_or_create_setting(
            "connect_key",
            lambda: str(100_000_000 + secrets.randbelow(900_000_000)),
        )
        self._last_rendezvous_pub_ts = 0.0

        self.pc_hostname = socket.gethostname() or ""
        default_station = initial_station_name or detect_os_user_display_name()
        saved_station = self._get_or_create_setting("station_name", lambda: default_station)
        if initial_station_name:
            self._set_setting("station_name", initial_station_name)
            self._set_setting("station_name_custom", "1")
            saved_station = initial_station_name
        elif (
            self._get_setting("station_name_custom") != "1"
            and self.pc_hostname
            and saved_station == self.pc_hostname
            and default_station
            and default_station != self.pc_hostname
        ):
            # Upgrade legacy auto-populated PC hostname to the proper OS user name
            self._set_setting("station_name", default_station)
            saved_station = default_station
        self.station_name = saved_station

        saved_role = self._get_or_create_setting("role", lambda: initial_role or "technician")
        if initial_role in ("technician", "advisor"):
            self._set_setting("role", initial_role)
            saved_role = initial_role
        self.role = saved_role if saved_role in ("technician", "advisor") else "technician"

        # Restore persisted peer link if any
        saved_peer_raw = self._get_setting("connected_peer_json")
        if saved_peer_raw:
            try:
                peer_obj = json.loads(saved_peer_raw)
                if isinstance(peer_obj, dict) and peer_obj.get("pair_token"):
                    peer_obj["online"] = False
                    self.connected_peer = peer_obj
            except json.JSONDecodeError:
                pass

        # Restore persisted custom CSV save folder on local desktop PCs
        if not self.cloud_mode:
            saved_csv_dir = (self._get_setting("csv_save_dir") or "").strip()
            if saved_csv_dir:
                try:
                    custom_dir = Path(saved_csv_dir).expanduser().resolve()
                    custom_dir.mkdir(parents=True, exist_ok=True)
                    self.csv_path = custom_dir / "approved_utility_requests.csv"
                    if (custom_dir / "equipment_bookings.json").exists():
                        self._recover_from_permanent_csvs()
                except Exception:
                    pass

        # Keep local CSV and equipment bookings JSON synced on startup on both Lab Technician and Lab in Charge PCs
        if self._has_approved_requests():
            self.write_approved_csv()
        if self.list_registered_students():
            self.write_students_csv()
        if self.list_all_bookings():
            self.write_bookings_json()

    @contextmanager
    def _db(self) -> Iterator[sqlite3.Connection]:
        conn = sqlite3.connect(str(self.db_path), timeout=30.0)
        conn.row_factory = sqlite3.Row
        changed = False
        try:
            yield conn
            changed = conn.total_changes > 0
            conn.commit()
        except Exception:
            conn.rollback()
            raise
        finally:
            conn.close()
        if changed and self._pg_store is not None and not self._pg_restoring:
            self._pg_store.save_from(self.db_path)

    def _init_db(self) -> None:
        with self._db() as conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS settings (
                    key TEXT PRIMARY KEY,
                    value TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS device_aliases (
                    device_key TEXT PRIMARY KEY,
                    user_name TEXT NOT NULL,
                    updated_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS users (
                    username TEXT PRIMARY KEY,
                    role TEXT NOT NULL,
                    salt_hex TEXT NOT NULL,
                    hash_hex TEXT NOT NULL,
                    full_name TEXT NOT NULL DEFAULT '',
                    roll_number TEXT NOT NULL DEFAULT '',
                    mobile_number TEXT NOT NULL DEFAULT '',
                    in_time TEXT NOT NULL DEFAULT '',
                    recovery_pin_hash TEXT NOT NULL DEFAULT '',
                    password_plain TEXT NOT NULL DEFAULT '',
                    recovery_pin_plain TEXT NOT NULL DEFAULT '',
                    created_at TEXT NOT NULL DEFAULT '',
                    account_status TEXT NOT NULL DEFAULT 'Active',
                    updated_at TEXT NOT NULL
                );

                CREATE TABLE IF NOT EXISTS equipment_specs (
                    spec_id TEXT PRIMARY KEY,
                    image_filename TEXT NOT NULL,
                    display_name TEXT NOT NULL,
                    sort_order INTEGER NOT NULL,
                    category TEXT NOT NULL,
                    spec_json TEXT NOT NULL,
                    updated_at TEXT NOT NULL
                );

                CREATE TABLE IF NOT EXISTS password_reset_otps (
                    email TEXT PRIMARY KEY,
                    otp_hash TEXT NOT NULL,
                    expires_at REAL NOT NULL,
                    attempts INTEGER NOT NULL DEFAULT 0,
                    created_at TEXT NOT NULL,
                    otp_plain TEXT NOT NULL DEFAULT '',
                    delivery_mode TEXT NOT NULL DEFAULT 'staff_queue'
                );

                CREATE TABLE IF NOT EXISTS equipment_bookings (
                    booking_id TEXT PRIMARY KEY,
                    equipment_name TEXT NOT NULL,
                    slot_date TEXT NOT NULL,
                    start_time TEXT NOT NULL,
                    booked_by_username TEXT NOT NULL,
                    booked_by_name TEXT NOT NULL,
                    roll_number TEXT NOT NULL DEFAULT '',
                    request_code TEXT NOT NULL DEFAULT '',
                    status TEXT NOT NULL DEFAULT 'BOOKED',
                    booked_at TEXT NOT NULL,
                    closed_at TEXT NOT NULL DEFAULT ''
                );

                CREATE TABLE IF NOT EXISTS utility_requests (
                    request_code TEXT PRIMARY KEY,
                    created_at TEXT NOT NULL,
                    person_name TEXT NOT NULL,
                    roll_number TEXT NOT NULL,
                    mobile_number TEXT NOT NULL,
                    advisor_name TEXT NOT NULL DEFAULT '',
                    department TEXT NOT NULL DEFAULT '',
                    in_time TEXT NOT NULL DEFAULT '',
                    purpose TEXT NOT NULL,
                    utility TEXT NOT NULL DEFAULT '',
                    start_time TEXT NOT NULL DEFAULT '',
                    schedule_when TEXT NOT NULL DEFAULT '',
                    remarks TEXT NOT NULL DEFAULT '',
                    technician_note TEXT NOT NULL DEFAULT '',
                    technician_station TEXT NOT NULL DEFAULT '',
                    origin_role TEXT NOT NULL DEFAULT 'technician',
                    submitted_by TEXT NOT NULL DEFAULT '',
                    status TEXT NOT NULL DEFAULT 'PENDING',
                    advisor_station TEXT NOT NULL DEFAULT '',
                    advisor_note TEXT NOT NULL DEFAULT '',
                    decided_at TEXT NOT NULL DEFAULT '',
                    filament_type TEXT NOT NULL DEFAULT '',
                    filament_weight TEXT NOT NULL DEFAULT '',
                    estimated_print_time TEXT NOT NULL DEFAULT '',
                    synced_to_peer INTEGER NOT NULL DEFAULT 0
                );
                """
            )
            # Backward-compatible schema migrations for existing SQLite databases
            user_cols = {str(r["name"]) for r in conn.execute("PRAGMA table_info(users)").fetchall()}
            for col, col_def in (
                ("full_name", "TEXT NOT NULL DEFAULT ''"),
                ("roll_number", "TEXT NOT NULL DEFAULT ''"),
                ("mobile_number", "TEXT NOT NULL DEFAULT ''"),
                ("in_time", "TEXT NOT NULL DEFAULT ''"),
                ("recovery_pin_hash", "TEXT NOT NULL DEFAULT ''"),
                ("password_plain", "TEXT NOT NULL DEFAULT ''"),
                ("recovery_pin_plain", "TEXT NOT NULL DEFAULT ''"),
                ("created_at", "TEXT NOT NULL DEFAULT ''"),
                ("account_status", "TEXT NOT NULL DEFAULT 'Active'"),
                ("local_csv_synced", "INTEGER NOT NULL DEFAULT 0"),
            ):
                if col not in user_cols:
                    try:
                        conn.execute(f"ALTER TABLE users ADD COLUMN {col} {col_def}")
                    except sqlite3.OperationalError:
                        pass
            conn.execute("UPDATE users SET created_at = updated_at WHERE created_at = '' AND updated_at != ''")
            conn.execute("UPDATE users SET account_status = 'Active' WHERE account_status = ''")
            otp_cols = {str(r["name"]) for r in conn.execute("PRAGMA table_info(password_reset_otps)").fetchall()}
            for col, col_def in (
                ("otp_plain", "TEXT NOT NULL DEFAULT ''"),
                ("delivery_mode", "TEXT NOT NULL DEFAULT 'staff_queue'"),
            ):
                if col not in otp_cols:
                    try:
                        conn.execute(f"ALTER TABLE password_reset_otps ADD COLUMN {col} {col_def}")
                    except sqlite3.OperationalError:
                        pass
            req_cols = {str(r["name"]) for r in conn.execute("PRAGMA table_info(utility_requests)").fetchall()}
            for col in (
                "submitted_by",
                "advisor_name",
                "department",
                "in_time",
                "start_time",
                "technician_note",
                "filament_type",
                "filament_weight",
                "estimated_print_time",
                "local_csv_synced",
            ):
                if col not in req_cols:
                    conn.execute(f"ALTER TABLE utility_requests ADD COLUMN {col} TEXT NOT NULL DEFAULT ''")

            for uname, default_pw, urole in DEFAULT_ACCOUNTS:
                salt_hex, hash_hex = _hash_password(default_pw)
                ts_now = now_str()
                conn.execute(
                    """
                    INSERT OR IGNORE INTO users (username, role, salt_hex, hash_hex, created_at, account_status, updated_at)
                    VALUES (?, ?, ?, ?, ?, 'Active', ?)
                    """,
                    (uname, urole, salt_hex, hash_hex, ts_now, ts_now),
                )
            self._load_and_upsert_equipment_specs(conn)

    def _get_setting(self, key: str) -> str | None:
        with self._db() as conn:
            row = conn.execute("SELECT value FROM settings WHERE key = ?", (key,)).fetchone()
            return str(row["value"]) if row else None

    def _set_setting(self, key: str, value: str) -> None:
        with self._db() as conn:
            conn.execute(
                "INSERT INTO settings (key, value) VALUES (?, ?) "
                "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                (key, value),
            )

    def _get_or_create_setting(self, key: str, factory: Any) -> str:
        existing = self._get_setting(key)
        if existing is not None:
            return existing
        val = str(factory())
        self._set_setting(key, val)
        return val

    def _persist_connected_peer(self) -> None:
        with self.lock:
            if self.connected_peer:
                self._set_setting("connected_peer_json", json.dumps(self.connected_peer))
            else:
                self._set_setting("connected_peer_json", "")

    def _resolve_equipment_dir(self, custom_dir: str | None) -> Path:
        candidates: list[Path] = []
        if custom_dir:
            candidates.append(Path(custom_dir))
        env_dir = os.getenv("LAB_DASH_EQUIPMENTS_DIR", "").strip()
        if env_dir:
            candidates.append(Path(env_dir))
        candidates.extend([
            DEFAULT_EQUIPMENTS_PATH,
            self.asset_dir / "Equipments",
            self.data_dir / "Equipments",
        ])
        for c in candidates:
            if c.exists() and c.is_dir():
                return c
        fallback = self.data_dir / "Equipments"
        fallback.mkdir(parents=True, exist_ok=True)
        return fallback

    def list_active_bookings(self) -> list[dict[str, Any]]:
        with self._db() as conn:
            rows = conn.execute(
                "SELECT * FROM equipment_bookings WHERE status = 'BOOKED' ORDER BY booked_at DESC"
            ).fetchall()
            return [dict(r) for r in rows]

    def list_all_bookings(self) -> list[dict[str, Any]]:
        with self._db() as conn:
            rows = conn.execute(
                "SELECT * FROM equipment_bookings ORDER BY booked_at DESC"
            ).fetchall()
            return [dict(r) for r in rows]

    def _ensure_booking_for_request(self, conn: sqlite3.Connection, rec: dict[str, Any] | sqlite3.Row) -> None:
        utility = str(rec["utility"] or "").strip() if rec is not None else ""
        req_code = str(rec["request_code"] or "").strip() if rec is not None else ""
        if not req_code or not utility or utility.lower() == "others":
            return
        existing = conn.execute(
            "SELECT 1 FROM equipment_bookings WHERE request_code = ? LIMIT 1",
            (req_code,),
        ).fetchone()
        if existing is not None:
            return
        created_at = str(rec["created_at"] or "") or now_str()
        slot_date = created_at[:10] if len(created_at) >= 10 else now_dt().strftime("%Y-%m-%d")
        start_time = str(rec["start_time"] or "").strip() or str(rec["schedule_when"] or "").strip() or "All Day"
        booked_by_user = str(rec["submitted_by"] or "").strip() or "technician"
        person_name = str(rec["person_name"] or "").strip()
        roll_number = str(rec["roll_number"] or "").strip()
        booking_id = f"BK-{now_dt().strftime('%Y%m%d-%H%M%S')}-{secrets.token_hex(2).upper()}"
        conn.execute(
            """
            INSERT OR IGNORE INTO equipment_bookings (
                booking_id, equipment_name, slot_date, start_time,
                booked_by_username, booked_by_name, roll_number, request_code, status, booked_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'BOOKED', ?)
            """,
            (
                booking_id,
                utility,
                slot_date,
                start_time,
                booked_by_user,
                person_name,
                roll_number,
                req_code,
                created_at,
            ),
        )

    def _resolve_equipment_specs_path(self) -> Path | None:
        candidates = [
            self.asset_dir / "equipment_specs.json",
            Path(__file__).resolve().parent / "equipment_specs.json",
            self.data_dir / "equipment_specs.json",
        ]
        for candidate in candidates:
            if candidate.exists() and candidate.is_file():
                return candidate
        return None

    def _load_and_upsert_equipment_specs(self, conn: sqlite3.Connection) -> None:
        spec_path = self._resolve_equipment_specs_path()
        if not spec_path:
            return
        try:
            raw_obj = json.loads(spec_path.read_text(encoding="utf-8"))
        except Exception:
            return
        items = raw_obj.get("equipments") if isinstance(raw_obj, dict) else raw_obj
        if not isinstance(items, list):
            return
        ts = now_str()
        loaded_spec_ids: list[str] = []
        for idx, item in enumerate(items, start=1):
            if not isinstance(item, dict):
                continue
            spec_id = str(item.get("spec_id", "")).strip()
            image_filename = str(item.get("image_filename", "")).strip()
            display_name = str(item.get("display_name", "")).strip()
            if not spec_id or not image_filename or not display_name:
                continue
            loaded_spec_ids.append(spec_id)
            sort_order = int(item.get("sort_order") or idx)
            category = str(item.get("category", "")).strip()
            stored_payload = {
                "is_3d_printer": bool(item.get("is_3d_printer", False)),
                "student_instruction": str(item.get("student_instruction", "") or ""),
                "is_composite": bool(item.get("is_composite", False)),
                "aliases": [str(a) for a in (item.get("aliases") or []) if str(a).strip()],
                "spec": item.get("spec") if isinstance(item.get("spec"), dict) else {},
            }
            conn.execute(
                """
                INSERT INTO equipment_specs (
                    spec_id, image_filename, display_name, sort_order, category, spec_json, updated_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(spec_id) DO UPDATE SET
                    image_filename = excluded.image_filename,
                    display_name = excluded.display_name,
                    sort_order = excluded.sort_order,
                    category = excluded.category,
                    spec_json = excluded.spec_json,
                    updated_at = excluded.updated_at
                """,
                (
                    spec_id,
                    image_filename,
                    display_name,
                    sort_order,
                    category,
                    json.dumps(stored_payload, ensure_ascii=False),
                    ts,
                ),
            )
        if loaded_spec_ids:
            placeholders = ",".join("?" for _ in loaded_spec_ids)
            conn.execute(
                f"DELETE FROM equipment_specs WHERE spec_id NOT IN ({placeholders})",
                tuple(loaded_spec_ids),
            )

    def list_equipment_specs(self) -> list[dict[str, Any]]:
        with self._db() as conn:
            rows = conn.execute(
                "SELECT spec_id, image_filename, display_name, sort_order, category, spec_json, updated_at "
                "FROM equipment_specs ORDER BY sort_order ASC, spec_id ASC"
            ).fetchall()
        specs: list[dict[str, Any]] = []
        for r in rows:
            try:
                meta = json.loads(str(r["spec_json"] or "{}"))
            except json.JSONDecodeError:
                meta = {}
            if not isinstance(meta, dict):
                meta = {}
            image_filename = str(r["image_filename"])
            display_name = str(r["display_name"])
            spec_obj = meta.get("spec") if isinstance(meta.get("spec"), dict) else {}
            specs.append(
                {
                    "spec_id": str(r["spec_id"]),
                    "sort_order": int(r["sort_order"]),
                    "image_filename": image_filename,
                    "display_name": display_name,
                    "name": display_name,
                    "category": str(r["category"]),
                    "is_3d_printer": bool(meta.get("is_3d_printer", False)),
                    "student_instruction": str(meta.get("student_instruction", "") or ""),
                    "is_composite": bool(meta.get("is_composite", False)),
                    "aliases": list(meta.get("aliases") or []),
                    "spec": spec_obj,
                    "image_url": f"/api/equipment/image/{urllib.parse.quote(image_filename)}",
                    "updated_at": str(r["updated_at"]),
                }
            )
        return specs

    def _equipment_match_keys(self, utility_name: str) -> list[str]:
        target = str(utility_name or "").strip().lower()
        if not target:
            return []
        for item in self.list_equipment_specs():
            image_filename = item["image_filename"]
            stem = Path(image_filename).stem
            keys = {
                item["display_name"].strip().lower(),
                image_filename.strip().lower(),
                stem.strip().lower(),
                stem.replace("_", " ").strip().lower(),
                item["spec_id"].strip().lower(),
            }
            for alias in item.get("aliases", []):
                a = str(alias).strip().lower()
                if a:
                    keys.add(a)
            if target in keys:
                return sorted(keys)
        return [target]

    def list_equipment(self) -> list[dict[str, Any]]:
        active_map: dict[str, dict[str, Any]] = {}
        for bk in self.list_active_bookings():
            active_map[str(bk["equipment_name"]).strip().lower()] = bk

        specs = self.list_equipment_specs()
        if specs:
            items: list[dict[str, Any]] = []
            for item in specs:
                image_filename = item["image_filename"]
                display_name = item["display_name"]
                aliases = [str(a) for a in item.get("aliases", []) if str(a).strip()]
                stem = Path(image_filename).stem
                match_keys = {
                    display_name.strip().lower(),
                    image_filename.strip().lower(),
                    stem.strip().lower(),
                    stem.replace("_", " ").strip().lower(),
                    item["spec_id"].strip().lower(),
                }
                for alias in aliases:
                    match_keys.add(alias.strip().lower())
                bk = None
                for key in match_keys:
                    if key in active_map:
                        bk = active_map[key]
                        break
                items.append(
                    {
                        "spec_id": item["spec_id"],
                        "sort_order": item["sort_order"],
                        "name": display_name,
                        "display_name": display_name,
                        "filename": image_filename,
                        "category": item["category"],
                        "is_3d_printer": item["is_3d_printer"],
                        "student_instruction": item["student_instruction"],
                        "is_composite": item["is_composite"],
                        "aliases": aliases,
                        "spec": item["spec"],
                        "image_url": item["image_url"],
                        "booked": bk is not None,
                        "booking": bk,
                    }
                )
            return items

        items = []
        if self.equipment_dir.exists() and self.equipment_dir.is_dir():
            for entry in sorted(self.equipment_dir.iterdir(), key=lambda p: p.name.lower()):
                if not entry.is_file():
                    continue
                ext = entry.suffix.lower()
                if ext not in EQUIPMENT_MIME_TYPES:
                    continue
                eq_name = entry.stem.replace("_", " ").strip()
                bk = active_map.get(eq_name.lower())
                items.append(
                    {
                        "name": eq_name,
                        "filename": entry.name,
                        "image_url": f"/api/equipment/image/{urllib.parse.quote(entry.name)}",
                        "booked": bk is not None,
                        "booking": bk,
                    }
                )
        return items

    def read_equipment_image(self, filename: str) -> tuple[bytes, str] | None:
        safe_name = Path(urllib.parse.unquote(filename)).name
        if not safe_name or safe_name != urllib.parse.unquote(filename):
            return None
        target = (self.equipment_dir / safe_name).resolve()
        try:
            target.relative_to(self.equipment_dir.resolve())
        except ValueError:
            return None
        if not target.exists() or not target.is_file():
            return None
        mime = EQUIPMENT_MIME_TYPES.get(target.suffix.lower())
        if not mime:
            return None
        return target.read_bytes(), mime

    def close_equipment_booking(self, booking_id: str) -> dict[str, Any]:
        bid = booking_id.strip()
        if not bid:
            raise ValueError("booking_id is required.")
        with self._db() as conn:
            row = conn.execute(
                "SELECT * FROM equipment_bookings WHERE booking_id = ?",
                (bid,),
            ).fetchone()
            if not row:
                raise ValueError("Booking not found.")
            closed_at = now_str()
            conn.execute(
                "UPDATE equipment_bookings SET status = 'CLOSED', closed_at = ? WHERE booking_id = ?",
                (closed_at, bid),
            )
            updated = dict(
                conn.execute(
                    "SELECT * FROM equipment_bookings WHERE booking_id = ?",
                    (bid,),
                ).fetchone()
            )
        self.write_bookings_json()
        return updated

    # ------------------------------------------------------------------
    # Authentication & Node Config
    # ------------------------------------------------------------------
    def register_student(self, data: dict[str, Any]) -> tuple[str, dict[str, str]]:
        full_name = str(data.get("full_name", "")).strip()
        raw_email = str(data.get("email") or data.get("username") or "").strip().lower()
        in_time = str(data.get("in_time", "")).strip()
        roll_number = str(data.get("roll_number", "")).strip()
        mobile_number = str(data.get("mobile_number", "")).strip()
        password = str(data.get("password", ""))
        confirm_password = str(data.get("confirm_password", ""))
        recovery_pin = str(data.get("recovery_pin", "")).strip()

        if not full_name:
            raise ValueError("Full Name is required.")
        if not roll_number:
            raise ValueError("Roll Number is required.")
        if any(ch.islower() for ch in roll_number):
            raise ValueError("Roll Number must be in UPPERCASE only (no lowercase letters allowed).")
        if not AMRITA_EMAIL_RE.fullmatch(raw_email):
            raise ValueError(
                "Please register using your Amrita email (@cb.students.amrita.edu or @cb.amrita.edu)."
            )
        if len(password) < 4:
            raise ValueError("Password must be at least 4 characters long.")
        if password != confirm_password:
            raise ValueError("Password and Confirm Password do not match.")
        if not recovery_pin or len(recovery_pin) < 4:
            raise ValueError("Recovery Key / PIN is mandatory and must be at least 4 characters long.")

        salt_hex, hash_hex = _hash_password(password)
        recovery_pin_hash = _hash_recovery_pin(recovery_pin)
        created_at = now_str()
        with self._db() as conn:
            existing = conn.execute(
                "SELECT 1 FROM users WHERE LOWER(username) = LOWER(?)",
                (raw_email,),
            ).fetchone()
            if existing:
                raise ValueError(f"Email '{raw_email}' is already registered. Please sign in.")
            conn.execute(
                """
                INSERT INTO users (
                    username, role, salt_hex, hash_hex, full_name, roll_number, mobile_number,
                    in_time, recovery_pin_hash, password_plain, recovery_pin_plain, created_at, account_status, updated_at
                ) VALUES (?, 'student', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'Active', ?)
                """,
                (
                    raw_email,
                    salt_hex,
                    hash_hex,
                    full_name[:80],
                    roll_number[:40],
                    mobile_number[:25],
                    in_time[:20],
                    recovery_pin_hash,
                    password,
                    recovery_pin[:40],
                    created_at,
                    created_at,
                ),
            )

        session_info = {
            "username": raw_email,
            "role": "student",
            "full_name": full_name[:80],
            "roll_number": roll_number[:40],
            "mobile_number": mobile_number[:25],
            "in_time": in_time[:20],
        }
        self._remove_deleted_student_email(raw_email)
        self.write_students_csv()
        token = secrets.token_hex(24)
        with self.lock:
            self.sessions[token] = session_info
        return token, dict(session_info)

    def login(self, username: str, password: str) -> str | None:
        lookup_user = username.strip().lower() if "@" in username else username
        with self._db() as conn:
            row = conn.execute(
                "SELECT username, role, salt_hex, hash_hex, full_name, roll_number, mobile_number, in_time FROM users WHERE username = ?",
                (lookup_user,),
            ).fetchone()
        if not row:
            return None
        if not _verify_password(password, str(row["salt_hex"]), str(row["hash_hex"])):
            return None

        user_role = str(row["role"])
        token = secrets.token_hex(24)
        with self.lock:
            self.sessions[token] = {
                "username": str(row["username"]),
                "role": user_role,
                "full_name": str(row["full_name"] or ""),
                "roll_number": str(row["roll_number"] or ""),
                "mobile_number": str(row["mobile_number"] or ""),
                "in_time": str(row["in_time"] or ""),
            }
            # Student logins (and concurrent Cloud Mode logins) must never overwrite the host PC's role
            if not self.cloud_mode and user_role in ("technician", "advisor"):
                self.role = user_role
                self._set_setting("role", user_role)

        if user_role in ("technician", "advisor") and self._has_approved_requests():
            self.write_approved_csv()
        return token

    def logout(self, token: str) -> None:
        with self.lock:
            self.sessions.pop(token, None)

    def get_session_user(self, token: str | None) -> dict[str, str] | None:
        if not token:
            return None
        with self.lock:
            info = self.sessions.get(token)
            return dict(info) if info else None

    def is_authenticated(self, token: str | None) -> bool:
        return self.get_session_user(token) is not None

    def reset_password(
        self,
        token: str,
        current_password: str,
        new_password: str,
        confirm_password: str,
    ) -> dict[str, str]:
        session_user = self.get_session_user(token)
        if not session_user:
            raise ValueError("Authentication required.")
        username = session_user["username"]

        if not current_password:
            raise ValueError("Current password is required.")
        if not new_password or len(new_password) < 4:
            raise ValueError("New password must be at least 4 characters long.")
        if new_password != confirm_password:
            raise ValueError("New password and confirm password do not match.")

        with self._db() as conn:
            row = conn.execute(
                "SELECT salt_hex, hash_hex FROM users WHERE username = ?",
                (username,),
            ).fetchone()
            if not row or not _verify_password(current_password, str(row["salt_hex"]), str(row["hash_hex"])):
                raise ValueError("Current password is incorrect.")

            new_salt, new_hash = _hash_password(new_password)
            if session_user.get("role") == "student":
                conn.execute(
                    "UPDATE users SET salt_hex = ?, hash_hex = ?, password_plain = ?, local_csv_synced = 0, updated_at = ? WHERE username = ?",
                    (new_salt, new_hash, new_password, now_str(), username),
                )
            else:
                conn.execute(
                    "UPDATE users SET salt_hex = ?, hash_hex = ?, updated_at = ? WHERE username = ?",
                    (new_salt, new_hash, now_str(), username),
                )
        if session_user.get("role") == "student":
            self.write_students_csv()
        return {"username": username, "role": session_user["role"]}

    @staticmethod
    def _send_otp_via_brevo(
        api_key: str,
        email: str,
        student_name: str,
        subject: str,
        body: str,
    ) -> None:
        sender_email = (
            os.getenv("SMTP_FROM", "").strip()
            or os.getenv("BREVO_SENDER_EMAIL", "").strip()
            or "noreply@amrita-lab-utility.onrender.com"
        )
        try:
            code, resp = http_json_request(
                "POST",
                "https://api.brevo.com/v3/smtp/email",
                payload={
                    "sender": {"name": "AIR Lab Dashboard", "email": sender_email},
                    "to": [{"email": email, "name": student_name}],
                    "subject": subject,
                    "textContent": body,
                },
                headers={"api-key": api_key},
                timeout=12.0,
            )
        except Exception as exc:
            raise OtpServiceUnavailableError(f"Failed to send OTP email via Brevo: {exc}") from exc
        if not (200 <= code < 300):
            err_detail = resp.get("message") or resp.get("error") or f"HTTP {code}"
            raise OtpServiceUnavailableError(f"Failed to send OTP email via Brevo: {err_detail}")

    @staticmethod
    def _send_otp_via_resend(
        api_key: str,
        email: str,
        subject: str,
        body: str,
    ) -> None:
        sender_email = (
            os.getenv("SMTP_FROM", "").strip()
            or os.getenv("RESEND_SENDER_EMAIL", "").strip()
            or "AIR Lab Dashboard <onboarding@resend.dev>"
        )
        try:
            code, resp = http_json_request(
                "POST",
                "https://api.resend.com/emails",
                payload={
                    "from": sender_email,
                    "to": [email],
                    "subject": subject,
                    "text": body,
                },
                headers={"Authorization": f"Bearer {api_key}"},
                timeout=12.0,
            )
        except Exception as exc:
            raise OtpServiceUnavailableError(f"Failed to send OTP email via Resend: {exc}") from exc
        if not (200 <= code < 300):
            err_detail = resp.get("message") or resp.get("error") or f"HTTP {code}"
            raise OtpServiceUnavailableError(f"Failed to send OTP email via Resend: {err_detail}")

    @staticmethod
    def _send_otp_via_apps_script(
        script_url: str,
        email: str,
        student_name: str,
        otp_code: str,
        subject: str,
        body: str,
    ) -> None:
        try:
            code, resp = http_json_request(
                "POST",
                script_url,
                payload={
                    "to": email,
                    "subject": subject,
                    "body": body,
                    "student_name": student_name,
                    "otp": otp_code,
                },
                timeout=15.0,
            )
        except Exception as exc:
            raise OtpServiceUnavailableError(f"Failed to send OTP email via Apps Script: {exc}") from exc
        if not (200 <= code < 300) or resp.get("ok") is False:
            err_detail = resp.get("error") or resp.get("message") or f"HTTP {code}"
            raise OtpServiceUnavailableError(f"Failed to send OTP email via Apps Script: {err_detail}")

    @staticmethod
    def _send_otp_via_smtp(email: str, subject: str, body: str) -> None:
        smtp_host = os.getenv("SMTP_HOST", "smtp.gmail.com").strip() or "smtp.gmail.com"
        smtp_port_raw = os.getenv("SMTP_PORT", "587").strip() or "587"
        try:
            smtp_port = int(smtp_port_raw)
        except ValueError as exc:
            raise OtpServiceUnavailableError(f"Invalid SMTP_PORT configuration: {smtp_port_raw}") from exc

        smtp_user = os.getenv("SMTP_USER", "").strip()
        smtp_pass = os.getenv("SMTP_PASS", "")
        smtp_from = os.getenv("SMTP_FROM", "").strip() or smtp_user or "noreply@amrita-lab-utility.local"
        use_ssl = os.getenv("SMTP_USE_SSL", "").strip().lower() in ("1", "true", "yes", "on")
        use_tls = os.getenv("SMTP_USE_TLS", "1").strip().lower() not in ("0", "false", "no", "off")

        msg = EmailMessage()
        msg["Subject"] = subject
        msg["From"] = smtp_from
        msg["To"] = email
        msg.set_content(body)

        try:
            if use_ssl:
                context = ssl.create_default_context()
                with smtplib.SMTP_SSL(smtp_host, smtp_port, timeout=15, context=context) as server:
                    if smtp_user and smtp_pass:
                        server.login(smtp_user, smtp_pass)
                    server.send_message(msg)
            else:
                with smtplib.SMTP(smtp_host, smtp_port, timeout=15) as server:
                    server.ehlo()
                    if use_tls and server.has_extn("starttls"):
                        context = ssl.create_default_context()
                        server.starttls(context=context)
                        server.ehlo()
                    if smtp_user and smtp_pass:
                        server.login(smtp_user, smtp_pass)
                    server.send_message(msg)
        except (smtplib.SMTPException, OSError) as exc:
            raise OtpServiceUnavailableError(f"Failed to send OTP email: {exc}") from exc

    def request_password_reset_otp(self, raw_email: str) -> tuple[str, str]:
        email = str(raw_email or "").strip().lower()
        if not AMRITA_EMAIL_RE.fullmatch(email):
            raise ValueError(
                "Please enter your registered Amrita email (@cb.students.amrita.edu or @cb.amrita.edu)."
            )

        with self._db() as conn:
            row = conn.execute(
                "SELECT username, full_name FROM users WHERE LOWER(username) = LOWER(?) AND role = 'student'",
                (email,),
            ).fetchone()
        if not row:
            raise ValueError("No registered student account found for this Amrita email.")
        student_name = str(row["full_name"] or "").strip() or email

        otp_code = f"{secrets.randbelow(1_000_000):06d}"
        otp_hash = _hash_otp(email, otp_code)
        expires_at = time.time() + 600.0
        created_at = now_str()

        email_subject = "AIR Lab Dashboard - Student Password Reset OTP"
        email_body = (
            f"Hello {student_name},\n\n"
            f"Your 6-digit OTP to reset your AIR Lab Utility Dashboard password is: {otp_code}\n\n"
            "This OTP is valid for 10 minutes. Do not share it with anyone.\n"
            "If you did not request a password reset, please ignore this email.\n\n"
            "School of Artificial Intelligence - AIR Lab\n"
        )

        brevo_key = os.getenv("BREVO_API_KEY", "").strip()
        resend_key = os.getenv("RESEND_API_KEY", "").strip()
        apps_script_url = os.getenv("APPS_SCRIPT_MAIL_URL", "").strip()
        smtp_user = os.getenv("SMTP_USER", "").strip()
        smtp_pass = os.getenv("SMTP_PASS", "")
        allow_unauth = os.getenv("SMTP_ALLOW_UNAUTH", "").strip().lower() in ("1", "true", "yes", "on")
        smtp_configured = bool((smtp_user and smtp_pass.strip()) or allow_unauth)

        otp_plain_to_store = ""
        if brevo_key:
            self._send_otp_via_brevo(brevo_key, email, student_name, email_subject, email_body)
            delivery_mode = "brevo"
            message = f"A 6-digit OTP has been sent to {email}. It is valid for 10 minutes."
        elif resend_key:
            self._send_otp_via_resend(resend_key, email, email_subject, email_body)
            delivery_mode = "resend"
            message = f"A 6-digit OTP has been sent to {email}. It is valid for 10 minutes."
        elif apps_script_url:
            self._send_otp_via_apps_script(apps_script_url, email, student_name, otp_code, email_subject, email_body)
            delivery_mode = "apps_script"
            message = f"A 6-digit OTP has been sent to {email}. It is valid for 10 minutes."
        elif smtp_configured:
            self._send_otp_via_smtp(email, email_subject, email_body)
            delivery_mode = "smtp"
            message = f"A 6-digit OTP has been sent to {email}. It is valid for 10 minutes."
        else:
            delivery_mode = "lab_staff_queue"
            otp_plain_to_store = otp_code
            message = (
                f"6-digit Reset Code generated for {email} (valid 10 min). "
                "Live automatic emailing isn't configured yet — ask Lab Technician Mr. Karthikeyan A "
                "(Ph: 96779 29751) or Lab in Charge Dr. Palmani Duraisamy to read your active 6-digit code "
                "from their dashboard, then enter it below."
            )

        with self._db() as conn:
            conn.execute(
                """
                INSERT INTO password_reset_otps (
                    email, otp_hash, expires_at, attempts, created_at, otp_plain, delivery_mode
                )
                VALUES (?, ?, ?, 0, ?, ?, ?)
                ON CONFLICT(email) DO UPDATE SET
                    otp_hash = excluded.otp_hash,
                    expires_at = excluded.expires_at,
                    attempts = 0,
                    created_at = excluded.created_at,
                    otp_plain = excluded.otp_plain,
                    delivery_mode = excluded.delivery_mode
                """,
                (email, otp_hash, expires_at, created_at, otp_plain_to_store, delivery_mode),
            )
            conn.execute(
                "UPDATE users SET local_csv_synced = 0 WHERE LOWER(username) = LOWER(?) AND role = 'student'",
                (email,),
            )

        self.write_students_csv()
        return delivery_mode, message

    def reset_password_by_pin(
        self,
        raw_email: str,
        raw_pin: str,
        new_password: str,
        confirm_password: str,
    ) -> str:
        email = str(raw_email or "").strip().lower()
        pin = str(raw_pin or "").strip()

        if not AMRITA_EMAIL_RE.fullmatch(email):
            raise ValueError(
                "Please enter your registered Amrita email (@cb.students.amrita.edu or @cb.amrita.edu)."
            )
        if not pin:
            raise ValueError("Please enter your Recovery Key / PIN.")
        if not new_password or len(new_password) < 4:
            raise ValueError("New password must be at least 4 characters long.")
        if new_password != confirm_password:
            raise ValueError("New password and confirm password do not match.")

        with self._db() as conn:
            user_row = conn.execute(
                "SELECT username, recovery_pin_hash FROM users WHERE LOWER(username) = LOWER(?) AND role = 'student'",
                (email,),
            ).fetchone()
            if not user_row:
                raise ValueError("No registered student account found for this Amrita email.")
            stored_pin_hash = str(user_row["recovery_pin_hash"] or "").strip()
            if not stored_pin_hash:
                raise ValueError(
                    "No Recovery PIN is set for this account. Please use the 6-Digit Reset OTP option."
                )
            if not _verify_recovery_pin(pin, stored_pin_hash):
                raise ValueError("Invalid Recovery PIN.")

            new_salt, new_hash = _hash_password(new_password)
            conn.execute(
                "UPDATE users SET salt_hex = ?, hash_hex = ?, password_plain = ?, local_csv_synced = 0, updated_at = ? WHERE LOWER(username) = LOWER(?) AND role = 'student'",
                (new_salt, new_hash, new_password, now_str(), email),
            )
            conn.execute("DELETE FROM password_reset_otps WHERE email = ?", (email,))
        self.write_students_csv()
        return "Password reset successfully using Recovery PIN. Please sign in with your new password."

    def list_pending_password_resets(self) -> list[dict[str, Any]]:
        now_ts = time.time()
        with self._db() as conn:
            rows = conn.execute(
                """
                SELECT p.email, COALESCE(u.full_name, '') AS full_name, p.otp_plain, p.created_at, p.expires_at
                FROM password_reset_otps p
                LEFT JOIN users u ON LOWER(u.username) = LOWER(p.email)
                WHERE p.otp_plain != '' AND p.expires_at > ? AND p.attempts < 5
                ORDER BY p.created_at DESC
                """,
                (now_ts,),
            ).fetchall()
        items: list[dict[str, Any]] = []
        for r in rows:
            remaining_sec = max(0.0, float(r["expires_at"]) - now_ts)
            expires_in_minutes = max(1, int((remaining_sec + 59) // 60))
            items.append(
                {
                    "email": str(r["email"]),
                    "full_name": str(r["full_name"] or r["email"]),
                    "otp_code": str(r["otp_plain"]),
                    "created_at": str(r["created_at"]),
                    "expires_in_minutes": expires_in_minutes,
                }
            )
        return items

    def verify_password_reset_otp(
        self,
        raw_email: str,
        raw_otp: str,
        new_password: str,
        confirm_password: str,
    ) -> str:
        email = str(raw_email or "").strip().lower()
        otp = str(raw_otp or "").strip()

        if not AMRITA_EMAIL_RE.fullmatch(email):
            raise ValueError(
                "Please enter your registered Amrita email (@cb.students.amrita.edu or @cb.amrita.edu)."
            )
        if not otp or len(otp) != 6 or not otp.isdigit():
            raise ValueError("Please enter a valid 6-digit numeric OTP.")
        if not new_password or len(new_password) < 4:
            raise ValueError("New password must be at least 4 characters long.")
        if new_password != confirm_password:
            raise ValueError("New password and confirm password do not match.")

        err_msg: str | None = None
        with self._db() as conn:
            user_row = conn.execute(
                "SELECT username, recovery_pin_hash FROM users WHERE LOWER(username) = LOWER(?) AND role = 'student'",
                (email,),
            ).fetchone()
            if not user_row:
                err_msg = "No registered student account found for this Amrita email."
            elif not str(user_row["recovery_pin_hash"] or "").strip():
                err_msg = "Password reset requires a registered Recovery Key / PIN on your account."
            else:
                otp_row = conn.execute(
                    "SELECT otp_hash, expires_at, attempts FROM password_reset_otps WHERE email = ?",
                    (email,),
                ).fetchone()
                if not otp_row:
                    err_msg = "No active OTP request found for this email. Please request a new OTP."
                elif time.time() > float(otp_row["expires_at"]):
                    conn.execute("DELETE FROM password_reset_otps WHERE email = ?", (email,))
                    err_msg = "OTP has expired. Please request a new OTP."
                elif int(otp_row["attempts"]) >= 5:
                    err_msg = "Maximum OTP attempts exceeded. Please request a new OTP."
                elif not _verify_otp(email, otp, str(otp_row["otp_hash"])):
                    new_attempts = int(otp_row["attempts"]) + 1
                    conn.execute(
                        "UPDATE password_reset_otps SET attempts = ? WHERE email = ?",
                        (new_attempts, email),
                    )
                    remaining = max(0, 5 - new_attempts)
                    err_msg = (
                        f"Invalid OTP. {remaining} attempt(s) remaining."
                        if remaining > 0
                        else "Invalid OTP. Maximum attempts exceeded; please request a new OTP."
                    )
                else:
                    new_salt, new_hash = _hash_password(new_password)
                    conn.execute(
                        "UPDATE users SET salt_hex = ?, hash_hex = ?, password_plain = ?, local_csv_synced = 0, updated_at = ? WHERE LOWER(username) = LOWER(?) AND role = 'student'",
                        (new_salt, new_hash, new_password, now_str(), email),
                    )
                    conn.execute("DELETE FROM password_reset_otps WHERE email = ?", (email,))
        if err_msg:
            raise ValueError(err_msg)
        self.write_students_csv()
        return "Password reset successfully. Please sign in with your new password."

    def update_config(
        self,
        role: str | None,
        station_name: str | None,
        session_token: str | None = None,
    ) -> dict[str, Any]:
        session_user = self.get_session_user(session_token) if session_token else None
        with self.lock:
            if role is not None:
                if role not in ("technician", "advisor"):
                    raise ValueError("Role must be 'technician' or 'advisor'.")
                if session_user and role != session_user["role"]:
                    raise ValueError(
                        "Role is locked to your logged-in account. Logout and sign in with the other account to switch roles."
                    )
                self.role = role
                self._set_setting("role", role)
            if station_name is not None:
                cleaned = station_name.strip()
                if cleaned:
                    self.station_name = cleaned[:60]
                    self._set_setting("station_name", self.station_name)
                    self._set_setting("station_name_custom", "1")

        if self._has_approved_requests():
            self.write_approved_csv()
        return {"role": self.role, "station_name": self.station_name}

    def _has_approved_requests(self) -> bool:
        with self._db() as conn:
            row = conn.execute(
                "SELECT 1 FROM utility_requests WHERE status IN ('PENDING', 'APPROVED') LIMIT 1"
            ).fetchone()
            return row is not None

    @staticmethod
    def _normalize_alias_key(mac: str = "", ip: str = "") -> str:
        cleaned_mac = mac.strip().lower().replace("-", ":")
        if re.fullmatch(r"[0-9a-f]{2}(:[0-9a-f]{2}){5}", cleaned_mac):
            return f"mac:{cleaned_mac}"
        cleaned_ip = ip.strip()
        if cleaned_ip:
            return f"ip:{cleaned_ip}"
        return ""

    def get_device_aliases(self) -> dict[str, str]:
        with self._db() as conn:
            rows = conn.execute("SELECT device_key, user_name FROM device_aliases").fetchall()
            return {str(r["device_key"]): str(r["user_name"]) for r in rows}

    def set_device_alias(self, alias_key: str, user_name: str) -> dict[str, str]:
        key = alias_key.strip().lower()
        if not key:
            raise ValueError("Device identifier is required.")
        cleaned = user_name.strip()[:60]
        with self._db() as conn:
            if cleaned:
                conn.execute(
                    """
                    INSERT INTO device_aliases (device_key, user_name, updated_at)
                    VALUES (?, ?, ?)
                    ON CONFLICT(device_key) DO UPDATE SET
                        user_name = excluded.user_name,
                        updated_at = excluded.updated_at
                    """,
                    (key, cleaned, now_str()),
                )
            else:
                conn.execute("DELETE FROM device_aliases WHERE device_key = ?", (key,))

        # Reflect updated alias immediately in cached scan results
        with self.lock:
            if self.last_network_scan and isinstance(self.last_network_scan.get("devices"), list):
                for dev in self.last_network_scan["devices"]:
                    if str(dev.get("alias_key", "")).lower() == key:
                        if cleaned:
                            dev["custom_alias"] = cleaned
                            dev["station_name"] = cleaned
                            dev["has_user_name"] = True
                        else:
                            dev["custom_alias"] = ""
                            dev["station_name"] = dev.get("auto_display_name") or dev.get("hostname") or dev.get("ip", "")
                            dev["has_user_name"] = bool(dev.get("auto_has_user_name"))
        return {"alias_key": key, "user_name": cleaned}

    def get_saved_advisor(self) -> dict[str, str] | None:
        key = normalize_connect_key(self._get_setting("saved_advisor_key") or "")
        if not key:
            return None
        return {
            "connect_key": key,
            "connect_key_formatted": format_connect_key(key),
            "station_name": self._get_setting("saved_advisor_name") or "Lab in Charge",
            "peer_id": self._get_setting("saved_advisor_peer_id") or "",
        }

    def set_saved_advisor(
        self,
        connect_key: str,
        station_name: str = "",
        peer_id: str = "",
    ) -> dict[str, str]:
        clean = normalize_connect_key(connect_key)
        if len(clean) != 9:
            raise ValueError("Lab in Charge ID must be a 9-digit Connect Key.")
        name = station_name.strip() or "Lab in Charge"
        with self.lock:
            self._set_setting("saved_advisor_key", clean)
            self._set_setting("saved_advisor_name", name[:60])
            self._set_setting("saved_advisor_peer_id", peer_id.strip())
            if self.connected_peer:
                peer_key = normalize_connect_key(str(self.connected_peer.get("connect_key", "")))
                if peer_key == clean:
                    self.connected_peer["peer_access"] = "advisor"
                elif self.role == "technician":
                    self.connected_peer["peer_access"] = "user"
                self._persist_connected_peer()
        return self.get_saved_advisor() or {}

    def clear_saved_advisor(self) -> None:
        with self.lock:
            self._set_setting("saved_advisor_key", "")
            self._set_setting("saved_advisor_name", "")
            self._set_setting("saved_advisor_peer_id", "")

    def _resolve_peer_access(self, peer_role: str, peer_connect_key: str, peer_name: str, peer_id: str) -> str:
        """Enforce Saved Lab in Charge ID on the Lab Technician PC.

        - First Advisor connection auto-saves that Advisor's 9-digit ID.
        - Any subsequent peer with a DIFFERENT ID is treated as 'user' until the Lab Technician promotes it.
        """
        if self.role != "technician":
            return peer_role
        clean_key = normalize_connect_key(peer_connect_key)
        saved = self.get_saved_advisor()
        if not saved:
            if peer_role == "advisor" and len(clean_key) == 9:
                self._set_setting("saved_advisor_key", clean_key)
                self._set_setting("saved_advisor_name", (peer_name or "Lab in Charge")[:60])
                self._set_setting("saved_advisor_peer_id", peer_id)
                return "advisor"
            return "advisor" if peer_role == "advisor" else "user"
        if clean_key and clean_key == saved["connect_key"]:
            if peer_name:
                self._set_setting("saved_advisor_name", peer_name[:60])
            return "advisor"
        return "user"

    def _publish_connect_key_record(self, force: bool = False) -> bool:
        st = self.tunnel.status()
        if not st.get("active") or not st.get("url"):
            return False
        now_ts = time.time()
        if not force and (now_ts - self._last_rendezvous_pub_ts) < 90.0:
            return True
        ok = KeyRendezvousClient.publish(
            self.connect_key,
            {
                "tunnel_url": st["url"],
                "station_name": self.station_name,
                "role": self.role,
                "instance_id": self.instance_id,
                "connect_key": self.connect_key,
                "ts": now_ts,
            },
        )
        if ok:
            self._last_rendezvous_pub_ts = now_ts
        return ok

    def public_hello(self) -> dict[str, Any]:
        ips = detect_lan_ips()
        with self.lock:
            return {
                "app": "lab_utility_dashboard",
                "version": APP_VERSION,
                "instance_id": self.instance_id,
                "connect_key": self.connect_key,
                "connect_key_formatted": format_connect_key(self.connect_key),
                "station_name": self.station_name,
                "pc_hostname": self.pc_hostname,
                "role": self.role,
                "http_port": self.http_port,
                "lan_ips": ips,
                "primary_ip": ips[0],
            }

    # ------------------------------------------------------------------
    # Discovery & Connection Handshake
    # ------------------------------------------------------------------
    def record_discovered_peer(self, info: dict[str, Any], source_ip: str | None = None) -> None:
        peer_id = str(info.get("instance_id", "")).strip()
        if not peer_id or peer_id == self.instance_id:
            return
        if info.get("app") != "lab_utility_dashboard":
            return
        peer_port = int(info.get("http_port", DEFAULT_HTTP_PORT))
        peer_ip = source_ip or str(info.get("primary_ip", "")).strip()
        if not peer_ip:
            return
        with self.lock:
            existing = self.discovered_peers.get(peer_id)
            if (
                existing
                and not str(existing.get("ip", "")).startswith("127.")
                and peer_ip.startswith("127.")
                and (time.time() - float(existing.get("last_seen_ts", 0))) < 10.0
            ):
                peer_ip = str(existing["ip"])

            self.discovered_peers[peer_id] = {
                "peer_id": peer_id,
                "connect_key": normalize_connect_key(str(info.get("connect_key", ""))),
                "station_name": str(info.get("station_name", "Lab-PC")),
                "role": str(info.get("role", "technician")),
                "ip": peer_ip,
                "port": peer_port,
                "last_seen_ts": time.time(),
                "last_seen": now_str(),
            }
            if self.connected_peer and self.connected_peer.get("peer_id") == peer_id:
                self.connected_peer["station_name"] = str(info.get("station_name", self.connected_peer["station_name"]))
                self.connected_peer["role"] = str(info.get("role", self.connected_peer["role"]))

    def get_active_discovered_peers(self) -> list[dict[str, Any]]:
        cutoff = time.time() - 18.0
        with self.lock:
            stale = [pid for pid, p in self.discovered_peers.items() if p["last_seen_ts"] < cutoff]
            for pid in stale:
                del self.discovered_peers[pid]
            return sorted(self.discovered_peers.values(), key=lambda x: (x["station_name"].lower(), x["ip"], x["port"]))

    @staticmethod
    def _read_arp_neighbors() -> dict[str, str]:
        """Return {ip: mac} of dynamic/unicast neighbors from OS ARP cache."""
        neighbors: dict[str, str] = {}
        kwargs: dict[str, Any] = {
            "capture_output": True,
            "text": True,
            "timeout": 3.0,
        }
        if os.name == "nt":
            kwargs["creationflags"] = getattr(subprocess, "CREATE_NO_WINDOW", 0x08000000)

        try:
            res = subprocess.run(["arp", "-a"], check=False, **kwargs)
            output = res.stdout or ""
        except Exception:
            return neighbors

        # Match IPv4 + MAC + type (e.g. "  192.168.1.1          aa-bb-cc-dd-ee-ff     dynamic")
        pattern = re.compile(
            r"(\d{1,3}(?:\.\d{1,3}){3})\s+([0-9a-fA-F]{2}(?:[:-][0-9a-fA-F]{2}){5})\s+(\w+)"
        )
        for match in pattern.finditer(output):
            ip_str, mac_str, entry_type = match.group(1), match.group(2).lower(), match.group(3).lower()
            parts = ip_str.split(".")
            first_octet = int(parts[0])
            last_octet = int(parts[3])
            # Skip loopback, multicast (224+), broadcast (.0 / .255), link-local (169.254), or static broadcast MAC
            if (
                first_octet == 127
                or first_octet >= 224
                or last_octet in (0, 255)
                or ip_str.startswith("169.254.")
                or mac_str in ("ff-ff-ff-ff-ff-ff", "ff:ff:ff:ff:ff:ff")
                or entry_type == "static"
            ):
                continue
            neighbors[ip_str] = mac_str.replace("-", ":")
        return neighbors

    @staticmethod
    def _query_netbios_info(ip: str, timeout: float = 0.45) -> tuple[str | None, str | None]:
        """Query Windows NetBIOS Node Status (UDP 137) for (logged_in_user, computer_name)."""
        pkt = (
            b"\x12\x34\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00"
            b"\x20CK" + b"A" * 30 + b"\x00\x00\x21\x00\x01"
        )
        computer_name: str | None = None
        user_name: str | None = None
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.settimeout(timeout)
                s.sendto(pkt, (ip, 137))
                data, _ = s.recvfrom(1024)
            if len(data) > 57:
                num_names = data[56]
                pos = 57
                for _ in range(num_names):
                    if pos + 18 > len(data):
                        break
                    raw_name = data[pos : pos + 15].decode("ascii", errors="ignore").strip()
                    suffix = data[pos + 15]
                    flags = struct.unpack("!H", data[pos + 16 : pos + 18])[0]
                    is_unique = not (flags & 0x8000)
                    if is_unique and raw_name:
                        if suffix == 0x00 and not computer_name:
                            computer_name = raw_name
                        elif suffix == 0x03 and not user_name:
                            user_name = raw_name
                    pos += 18
        except OSError:
            pass
        if user_name and computer_name and user_name.upper() == computer_name.upper():
            user_name = None
        return user_name, computer_name

    @classmethod
    def _query_netbios_name(cls, ip: str, timeout: float = 0.45) -> str | None:
        """Backward-compatible helper returning Windows NetBIOS computer name."""
        _, computer_name = cls._query_netbios_info(ip, timeout=timeout)
        return computer_name

    @staticmethod
    def _extract_friendly_user_from_hostname(hostname: str) -> tuple[str | None, str | None]:
        """Extract a human-friendly user/owner name from common OS hostname patterns.

        Returns (friendly_name, category_hint) where category_hint is e.g. 'User', 'Printer', or None.
        Examples:
          - 'sibu-Latitude-3550' -> ('Sibu', 'User')
          - 'ror-technologies-MS-7E12' -> ('Ror Technologies', 'User')
          - 'BRN94DDF858235D' -> ('Brother Printer', 'Printer')
          - '202526JANC0420' -> (None, None)  (raw institutional asset tag)
        """
        cleaned = hostname.strip()
        if not cleaned:
            return None, None

        # Known network printer prefixes (Brother BRN/BRW, HP NPI, Epson, Canon)
        if re.match(r"^(BRN|BRW)[0-9A-Fa-f]{6,}$", cleaned):
            return "Brother Network Printer", "Printer"
        if re.match(r"^(NPI|EPSON|Canon)[0-9A-Za-z\-]{4,}$", cleaned, re.IGNORECASE):
            return "Network Printer", "Printer"

        # Common Linux/Ubuntu/macOS "<username>-<hardware-model>" hostnames
        hw_suffix_pattern = re.compile(
            r"^(?P<user>[A-Za-z][A-Za-z0-9._\-]{1,32}?)[-_]"
            r"(?:Latitude|Inspiron|OptiPlex|Precision|Vostro|XPS|ThinkPad|ThinkCentre|ThinkStation|"
            r"IdeaPad|Legion|Yoga|ProBook|EliteBook|Pavilion|Envy|Spectre|ZBook|Omen|Victus|"
            r"VivoBook|ZenBook|ROG|TUF|Aspire|Swift|Nitro|Predator|Surface|MacBook|iMac|Mac|"
            r"MS-[0-9A-Za-z]+|B\d{3}M?|Z\d{3}|X\d{3}|H\d{3}|Desktop|Laptop|Workstation|Ubuntu|Linux|PC)"
            r"(?:[-_].*)?$",
            re.IGNORECASE,
        )
        m = hw_suffix_pattern.match(cleaned)
        if m:
            user_part = m.group("user").strip("-_. ")
            # Avoid extracting generic manufacturer or asset prefixes
            if user_part and user_part.lower() not in (
                "desktop",
                "laptop",
                "win",
                "windows",
                "pc",
                "user",
                "admin",
                "localhost",
                "android",
                "iphone",
                "ipad",
            ):
                return _format_user_label(user_part), "User"

        # Apple/macOS style: "Sibus-MacBook-Pro" / "Arjuns-iPhone"
        possessive_match = re.match(
            r"^(?P<user>[A-Za-z][A-Za-z0-9]{1,24})s[-_](?:MacBook|iMac|iPhone|iPad|Mac|Laptop|PC)",
            cleaned,
            re.IGNORECASE,
        )
        if possessive_match:
            return _format_user_label(possessive_match.group("user")), "User"

        return None, None

    @staticmethod
    def _decode_dns_name(data: bytes, offset: int) -> tuple[str, int]:
        labels: list[str] = []
        jumped = False
        orig_offset = offset
        seen: set[int] = set()
        while offset < len(data):
            if offset in seen:
                break
            seen.add(offset)
            length = data[offset]
            if length == 0:
                offset += 1
                break
            if (length & 0xC0) == 0xC0 and offset + 1 < len(data):
                ptr = ((length & 0x3F) << 8) | data[offset + 1]
                if not jumped:
                    orig_offset = offset + 2
                    jumped = True
                offset = ptr
                continue
            offset += 1
            if offset + length > len(data):
                break
            labels.append(data[offset : offset + length].decode("utf-8", errors="ignore"))
            offset += length
        return ".".join(labels), (orig_offset if jumped else offset)

    @classmethod
    def _query_mdns_ptr_name(cls, ip: str, timeout: float = 0.45) -> str | None:
        """Query unicast mDNS PTR (UDP 5353) to retrieve .local PC/Mac/Linux hostname."""
        parts = ip.split(".")
        if len(parts) != 4:
            return None
        labels = list(reversed(parts)) + ["in-addr", "arpa"]
        qname = b"".join(bytes([len(l)]) + l.encode("ascii") for l in labels) + b"\x00"
        pkt = b"\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00" + qname + b"\x00\x0c\x00\x01"
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.settimeout(timeout)
                s.sendto(pkt, (ip, 5353))
                data, _ = s.recvfrom(2048)
            if len(data) < 12:
                return None
            qdcount, ancount = struct.unpack("!HH", data[4:8])
            if ancount < 1:
                return None
            offset = 12
            for _ in range(qdcount):
                _, offset = cls._decode_dns_name(data, offset)
                offset += 4
            for _ in range(ancount):
                if offset >= len(data):
                    break
                _, offset = cls._decode_dns_name(data, offset)
                if offset + 10 > len(data):
                    break
                rtype, _rclass, _ttl, rdlen = struct.unpack("!HHIH", data[offset : offset + 10])
                offset += 10
                if rtype == 12 and offset + rdlen <= len(data):  # PTR
                    ptr_name, _ = cls._decode_dns_name(data, offset)
                    cleaned = ptr_name.rstrip(".")
                    for suffix in (".local", ".lan", ".home", ".localdomain"):
                        if cleaned.lower().endswith(suffix):
                            cleaned = cleaned[: -len(suffix)]
                    if cleaned and cleaned != ip:
                        return cleaned
                offset += rdlen
        except OSError:
            pass
        return None

    @staticmethod
    def _is_private_randomized_mac(mac: str) -> bool:
        """Check locally administered MAC bit (typically mobile phones/tablets with private Wi-Fi MAC)."""
        cleaned = mac.strip().lower().replace("-", ":")
        if len(cleaned) < 2:
            return False
        try:
            first_octet = int(cleaned[:2], 16)
            return bool(first_octet & 0x02)
        except ValueError:
            return False

    @classmethod
    def _resolve_device_hostname(cls, ip: str, mac: str = "", dns_timeout: float = 1.0) -> tuple[str, str, str]:
        """Resolve PC/laptop user name and hostname using NetBIOS -> mDNS PTR -> bounded OS Reverse DNS.

        Returns (display_name, raw_hostname, name_source).
        Strictly bounded in time so unnamed phones never stall scans.
        """
        # 1. NetBIOS Node Status (Windows PCs & laptops, <= 0.35s)
        nb_user, nb_host = cls._query_netbios_info(ip, timeout=0.35)
        if nb_user:
            return _format_user_label(nb_user), (nb_host or nb_user), "Windows User (NetBIOS)"
        if nb_host:
            friendly, hint = cls._extract_friendly_user_from_hostname(nb_host)
            if friendly:
                src = "Network Printer" if hint == "Printer" else "Windows NetBIOS"
                return friendly, nb_host, src
            return nb_host, nb_host, "Windows NetBIOS"

        # 2. Unicast mDNS Reverse PTR (Windows 10/11, macOS, Linux, iOS, <= 0.35s)
        mdns = cls._query_mdns_ptr_name(ip, timeout=0.35)
        if mdns:
            friendly, hint = cls._extract_friendly_user_from_hostname(mdns)
            if friendly:
                src = "Network Printer" if hint == "Printer" else "User (from mDNS)"
                return friendly, mdns, src
            return mdns, mdns, "mDNS"

        # 3. Bounded OS Reverse DNS / Router DNS / LLMNR (non-blocking cap via daemon thread)
        dns_holder: list[str] = []
        done_ev = threading.Event()

        def _rdns_worker() -> None:
            try:
                host, _, _ = socket.gethostbyaddr(ip)
                cleaned = host.strip().rstrip(".")
                for suffix in (".local", ".lan", ".home", ".localdomain"):
                    if cleaned.lower().endswith(suffix):
                        cleaned = cleaned[: -len(suffix)]
                if cleaned and cleaned != ip:
                    dns_holder.append(cleaned)
            except OSError:
                pass
            finally:
                done_ev.set()

        threading.Thread(target=_rdns_worker, daemon=True).start()
        done_ev.wait(timeout=dns_timeout)
        if dns_holder:
            rdns = dns_holder[0]
            friendly, hint = cls._extract_friendly_user_from_hostname(rdns)
            if friendly:
                src = "Network Printer" if hint == "Printer" else "User (from LAN DNS)"
                return friendly, rdns, src
            return rdns, rdns, "LAN DNS"

        # 4. Descriptive fallback when device does not advertise a hostname
        if ip.endswith(".1"):
            return "Wi-Fi Router / Gateway", "", "Gateway"
        if cls._is_private_randomized_mac(mac):
            return "Mobile / Private-MAC Device", "", "Randomized MAC"
        return "Unnamed Wi-Fi Device", "", "No Hostname Advertised"

    @staticmethod
    def _probe_dashboard_endpoint(ip: str, port: int, timeout: float = 0.4) -> dict[str, Any] | None:
        try:
            with socket.create_connection((ip, port), timeout=timeout):
                pass
        except OSError:
            return None

        try:
            code, info = http_json_request("GET", f"http://{ip}:{port}/api/peer/hello", timeout=0.9)
            if code == 200 and isinstance(info, dict) and info.get("app") == "lab_utility_dashboard":
                return info
        except Exception:
            return None
        return None

    def scan_wifi_devices(self, extra_ports: list[int] | None = None) -> dict[str, Any]:
        """Actively scan the current Wi-Fi subnet + ARP table to list connected devices and open dashboards."""
        lan_ips = detect_lan_ips()
        primary_ip = lan_ips[0]
        arp_map = self._read_arp_neighbors()

        subnet_prefix = ""
        subnet_ips: list[str] = []
        ip_parts = primary_ip.split(".")
        if len(ip_parts) == 4 and not primary_ip.startswith("127."):
            subnet_prefix = f"{ip_parts[0]}.{ip_parts[1]}.{ip_parts[2]}"
            subnet_ips = [f"{subnet_prefix}.{i}" for i in range(1, 255)]

        # Combine /24 subnet IPs + any ARP neighbor IPs (handles /16 or /20 campus Wi-Fi too)
        all_target_ips: list[str] = []
        seen_ips: set[str] = set()
        for candidate_ip in [*subnet_ips, *arp_map.keys()]:
            if candidate_ip not in seen_ips:
                seen_ips.add(candidate_ip)
                all_target_ips.append(candidate_ip)

        # Build (ip, port) probe targets:
        # - Check default port 8765 across the entire Wi-Fi subnet
        # - Check fallback ports (8766..8768) on active ARP hosts, local LAN IP, and 127.0.0.1
        extra_port_set = {int(p) for p in (extra_ports or []) if 1 <= int(p) <= 65535}
        multi_ports = sorted({*range(DEFAULT_HTTP_PORT, DEFAULT_HTTP_PORT + 4), *PORT_SCAN_RANGE, *extra_port_set})

        probe_targets: set[tuple[str, int]] = set()
        for ip in all_target_ips:
            probe_targets.add((ip, DEFAULT_HTTP_PORT))
            for ep in extra_port_set:
                probe_targets.add((ip, ep))

        for ip in [*arp_map.keys(), *lan_ips, "127.0.0.1"]:
            for p in multi_ports:
                probe_targets.add((ip, p))

        found_dashboards: dict[str, dict[str, Any]] = {}
        dashboard_ips: set[str] = set()

        with concurrent.futures.ThreadPoolExecutor(max_workers=64) as pool:
            future_map = {
                pool.submit(self._probe_dashboard_endpoint, ip, port, 0.35): (ip, port)
                for (ip, port) in probe_targets
            }
            for fut in concurrent.futures.as_completed(future_map):
                ip, port = future_map[fut]
                info = fut.result()
                if not info:
                    continue
                inst_id = str(info.get("instance_id", "")).strip()
                if not inst_id or inst_id == self.instance_id:
                    continue

                self.record_discovered_peer(info, source_ip=ip)
                dashboard_ips.add(ip)

                # Prefer non-loopback LAN IP over 127.0.0.1 if same instance responded on both
                prev = found_dashboards.get(inst_id)
                if prev and not prev["ip"].startswith("127.") and ip.startswith("127."):
                    continue

                is_curr_connected = bool(self.connected_peer and self.connected_peer.get("peer_id") == inst_id)
                found_dashboards[inst_id] = {
                    "device_key": f"dash-{inst_id}",
                    "dashboard_open": True,
                    "is_connected": is_curr_connected,
                    "peer_id": inst_id,
                    "station_name": str(info.get("station_name", "Lab-User")),
                    "hostname": str(info.get("pc_hostname", "")),
                    "role": str(info.get("role", "technician")),
                    "ip": ip,
                    "port": int(info.get("http_port", port)),
                    "address": f"{ip}:{int(info.get('http_port', port))}",
                    "mac": arp_map.get(ip, "Local PC" if ip in (*lan_ips, "127.0.0.1") else ""),
                }

        # Re-read ARP cache after the /24 TCP sweep so newly ARP-resolved Wi-Fi devices are captured too
        fresh_arp = self._read_arp_neighbors()
        newly_seen_arp_ips = [ip for ip in fresh_arp if ip not in arp_map and ip not in dashboard_ips]
        arp_map.update(fresh_arp)

        # Probe fallback ports (8766..8768) on any newly discovered live ARP hosts
        if newly_seen_arp_ips:
            fallback_targets = [
                (ip, p)
                for ip in newly_seen_arp_ips
                for p in range(DEFAULT_HTTP_PORT + 1, DEFAULT_HTTP_PORT + 4)
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=24) as pool:
                fb_map = {
                    pool.submit(self._probe_dashboard_endpoint, ip, port, 0.35): (ip, port)
                    for (ip, port) in fallback_targets
                }
                for fut in concurrent.futures.as_completed(fb_map):
                    ip, port = fb_map[fut]
                    info = fut.result()
                    if not info:
                        continue
                    inst_id = str(info.get("instance_id", "")).strip()
                    if not inst_id or inst_id == self.instance_id:
                        continue
                    self.record_discovered_peer(info, source_ip=ip)
                    dashboard_ips.add(ip)
                    is_curr_connected = bool(self.connected_peer and self.connected_peer.get("peer_id") == inst_id)
                    found_dashboards[inst_id] = {
                        "device_key": f"dash-{inst_id}",
                        "dashboard_open": True,
                        "is_connected": is_curr_connected,
                        "peer_id": inst_id,
                        "station_name": str(info.get("station_name", "Lab-User")),
                        "hostname": str(info.get("pc_hostname", "")),
                        "role": str(info.get("role", "technician")),
                        "ip": ip,
                        "port": int(info.get("http_port", port)),
                        "address": f"{ip}:{int(info.get('http_port', port))}",
                        "mac": arp_map.get(ip, ""),
                    }

        saved_aliases = self.get_device_aliases()

        # Fill in MAC address + alias metadata for open dashboards
        for item in found_dashboards.values():
            if not item["mac"] and item["ip"] in arp_map:
                item["mac"] = arp_map[item["ip"]]
            alias_key = self._normalize_alias_key(item.get("mac", ""), item.get("ip", ""))
            custom_alias = saved_aliases.get(alias_key, "")
            item["alias_key"] = alias_key
            item["custom_alias"] = custom_alias
            item["auto_display_name"] = item["station_name"]
            item["auto_has_user_name"] = True
            item["has_user_name"] = True
            if custom_alias:
                item["station_name"] = custom_alias

        # Resolve PC / laptop hostnames in parallel for all non-dashboard ARP devices
        other_arp_entries = [
            (arp_ip, mac)
            for arp_ip, mac in sorted(arp_map.items(), key=lambda kv: [int(x) for x in kv[0].split(".")])
            if arp_ip not in dashboard_ips and arp_ip not in lan_ips
        ]

        resolved_names: dict[str, tuple[str, str, str]] = {}
        if other_arp_entries:
            with concurrent.futures.ThreadPoolExecutor(max_workers=24) as pool:
                name_futs = {
                    pool.submit(self._resolve_device_hostname, arp_ip, mac): arp_ip
                    for arp_ip, mac in other_arp_entries
                }
                for fut in concurrent.futures.as_completed(name_futs):
                    arp_ip = name_futs[fut]
                    try:
                        resolved_names[arp_ip] = fut.result()
                    except Exception:
                        resolved_names[arp_ip] = ("Unnamed Wi-Fi Device", "", "")

        devices: list[dict[str, Any]] = sorted(
            found_dashboards.values(),
            key=lambda d: (0 if d["role"] == "advisor" else 1, d["station_name"].lower(), d["ip"]),
        )

        # Append other active connected devices on the same Wi-Fi (named users/PCs first, unnamed/mobile after)
        other_devices: list[dict[str, Any]] = []
        for arp_ip, mac in other_arp_entries:
            disp_name, raw_host, name_source = resolved_names.get(arp_ip, ("Unnamed Wi-Fi Device", "", ""))
            has_real_hostname = bool(raw_host)
            auto_has_user_name = name_source in (
                "Windows User (NetBIOS)",
                "User (from mDNS)",
                "User (from LAN DNS)",
            )
            alias_key = self._normalize_alias_key(mac, arp_ip)
            custom_alias = saved_aliases.get(alias_key, "")
            final_name = custom_alias or disp_name
            other_devices.append(
                {
                    "device_key": f"arp-{arp_ip}",
                    "alias_key": alias_key,
                    "custom_alias": custom_alias,
                    "auto_display_name": disp_name,
                    "auto_has_user_name": auto_has_user_name,
                    "has_user_name": bool(custom_alias) or auto_has_user_name,
                    "dashboard_open": False,
                    "peer_id": "",
                    "station_name": final_name,
                    "hostname": raw_host,
                    "name_source": name_source,
                    "has_hostname": has_real_hostname,
                    "role": "",
                    "ip": arp_ip,
                    "port": DEFAULT_HTTP_PORT,
                    "address": f"{arp_ip}:{DEFAULT_HTTP_PORT}",
                    "mac": mac,
                }
            )

        other_devices.sort(
            key=lambda d: (
                0 if d["has_user_name"] else (1 if d["has_hostname"] else (3 if d["name_source"] == "Gateway" else 2)),
                d["station_name"].lower(),
                [int(x) for x in d["ip"].split(".")],
            )
        )
        devices.extend(other_devices)

        scan_summary = {
            "scanned_at": now_str(),
            "primary_ip": primary_ip,
            "subnet": f"{subnet_prefix}.0/24" if subnet_prefix else "Localhost",
            "dashboard_count": len(found_dashboards),
            "other_device_count": len(devices) - len(found_dashboards),
            "total_count": len(devices),
            "devices": devices,
        }
        with self.lock:
            self.last_network_scan = scan_summary
        return scan_summary

    @staticmethod
    def parse_target_address(address: str) -> tuple[str, int]:
        cleaned = address.strip()
        if cleaned.startswith("http://"):
            cleaned = cleaned[len("http://") :]
        elif cleaned.startswith("https://"):
            cleaned = cleaned[len("https://") :]
        cleaned = cleaned.rstrip("/")
        if ":" in cleaned:
            host_part, port_str = cleaned.rsplit(":", 1)
            return host_part.strip(), int(port_str.strip())
        return cleaned, DEFAULT_HTTP_PORT

    def send_connection_request(
        self,
        target_address: str,
        target_url: str = "",
        my_peer_url: str = "",
        target_connect_key: str = "",
    ) -> dict[str, Any]:
        cleaned_target_url = target_url.strip().rstrip("/")
        if cleaned_target_url and (cleaned_target_url.startswith("http://") or cleaned_target_url.startswith("https://")):
            parsed_u = urllib.parse.urlsplit(cleaned_target_url)
            target_ip = parsed_u.hostname or cleaned_target_url
            target_port = parsed_u.port or (443 if parsed_u.scheme == "https" else 80)
            base_url = cleaned_target_url
        else:
            target_ip, target_port = self.parse_target_address(target_address)
            if not target_ip:
                raise ValueError("Target PC IP address or Connect Key is required.")
            lan_ips = detect_lan_ips()
            if target_port == self.http_port and target_ip in ("127.0.0.1", "localhost", *lan_ips):
                raise ValueError("Cannot send a connection request to this exact same instance.")
            base_url = f"http://{target_ip}:{target_port}"

        lan_ips = detect_lan_ips()
        my_ip = determine_outbound_ip_for_target(target_ip, lan_ips[0]) if not cleaned_target_url else lan_ips[0]
        req_id = f"CONN-{secrets.token_hex(6).upper()}"
        payload = {
            "request_id": req_id,
            "peer_id": self.instance_id,
            "connect_key": self.connect_key,
            "station_name": self.station_name,
            "role": self.role,
            "peer_ip": my_ip,
            "peer_port": self.http_port,
            "peer_url": my_peer_url.strip().rstrip("/"),
        }
        url = f"{base_url}/api/peer/connect-request"
        try:
            status_code, resp = http_json_request("POST", url, payload=payload, timeout=6.0)
        except Exception as exc:
            raise RuntimeError(f"Could not reach peer at {base_url} ({exc}).") from exc

        if status_code != 200 or not resp.get("ok"):
            raise RuntimeError(resp.get("error", f"Peer returned HTTP {status_code}"))

        with self.lock:
            self.outgoing_request = {
                "request_id": req_id,
                "target_ip": target_ip,
                "target_port": target_port,
                "target_url": cleaned_target_url,
                "target_connect_key": normalize_connect_key(str(resp.get("connect_key", target_connect_key))),
                "target_name": resp.get("station_name", f"{target_ip}:{target_port}"),
                "target_role": resp.get("role", ""),
                "status": "pending",
                "sent_at": now_str(),
            }
        return self.outgoing_request

    def _direct_connect_to_target(
        self,
        base_url: str,
        target_connect_key: str,
        target_ip: str,
        target_port: int,
        target_url: str = "",
        my_peer_url: str = "",
    ) -> dict[str, Any]:
        lan_ips = detect_lan_ips()
        my_ip = determine_outbound_ip_for_target(target_ip, lan_ips[0]) if not target_url else lan_ips[0]
        payload = {
            "peer_id": self.instance_id,
            "connect_key": self.connect_key,
            "target_connect_key": target_connect_key,
            "station_name": self.station_name,
            "role": self.role,
            "peer_ip": my_ip,
            "peer_port": self.http_port,
            "peer_url": my_peer_url.strip().rstrip("/"),
        }
        url = f"{base_url.rstrip('/')}/api/peer/connect-direct"
        try:
            status_code, resp = http_json_request("POST", url, payload=payload, timeout=6.0)
        except Exception as exc:
            raise RuntimeError(f"Could not reach peer at {base_url} ({exc}).") from exc

        if status_code != 200 or not resp.get("ok"):
            raise RuntimeError(resp.get("error", f"Peer rejected key connection (HTTP {status_code})."))

        pair_token = str(resp.get("pair_token", "")).strip()
        peer_id = str(resp.get("peer_id", "")).strip()
        peer_role = str(resp.get("role", "advisor"))
        peer_name = str(resp.get("station_name", "Remote-PC"))
        peer_key = normalize_connect_key(str(resp.get("connect_key", target_connect_key)))
        final_peer_url = str(resp.get("peer_url", "")).strip().rstrip("/") or target_url.strip().rstrip("/")

        with self.lock:
            self.outgoing_request = None
            peer_access = self._resolve_peer_access(peer_role, peer_key, peer_name, peer_id)
            self.connected_peer = {
                "peer_id": peer_id,
                "connect_key": peer_key,
                "station_name": peer_name,
                "role": peer_role,
                "peer_access": peer_access,
                "ip": target_ip,
                "port": target_port,
                "peer_url": final_peer_url,
                "pair_token": pair_token,
                "connected_at": now_str(),
                "last_seen": now_str(),
                "online": True,
            }
            self._persist_connected_peer()

        threading.Thread(target=self.sync_with_peer, daemon=True).start()
        return {"status": "connected", "connected_peer": self.public_peer_view()}

    def receive_peer_connect_direct(self, payload: dict[str, Any], caller_ip: str) -> dict[str, Any]:
        peer_id = str(payload.get("peer_id", "")).strip()
        supplied_key = normalize_connect_key(str(payload.get("target_connect_key", "")))
        if not peer_id:
            raise ValueError("Invalid direct connection payload.")
        if peer_id == self.instance_id:
            raise ValueError("Cannot connect an instance to itself.")
        if supplied_key != self.connect_key:
            raise PermissionError("Invalid Connect Key for this PC.")

        peer_port = int(payload.get("peer_port", DEFAULT_HTTP_PORT))
        reported_ip = str(payload.get("peer_ip", "")).strip()
        peer_url = str(payload.get("peer_url", "")).strip().rstrip("/")
        peer_key = normalize_connect_key(str(payload.get("connect_key", "")))
        peer_role = str(payload.get("role", "technician"))
        peer_name = str(payload.get("station_name", "Remote-PC"))
        effective_ip = caller_ip if caller_ip and not caller_ip.startswith("127.") else (reported_ip or caller_ip)
        pair_token = secrets.token_hex(24)

        tun = self.tunnel.status()
        my_peer_url = str(tun.get("url", "")).strip().rstrip("/") if peer_url and tun.get("active") else ""

        with self.lock:
            self.outgoing_request = None
            peer_access = self._resolve_peer_access(peer_role, peer_key, peer_name, peer_id)
            self.connected_peer = {
                "peer_id": peer_id,
                "connect_key": peer_key,
                "station_name": peer_name,
                "role": peer_role,
                "peer_access": peer_access,
                "ip": effective_ip,
                "port": peer_port,
                "peer_url": peer_url,
                "pair_token": pair_token,
                "connected_at": now_str(),
                "last_seen": now_str(),
                "online": True,
            }
            self._persist_connected_peer()

        threading.Thread(target=self.sync_with_peer, daemon=True).start()
        return {
            "ok": True,
            "pair_token": pair_token,
            "peer_id": self.instance_id,
            "connect_key": self.connect_key,
            "station_name": self.station_name,
            "role": self.role,
            "peer_url": my_peer_url,
        }

    def connect_by_key(self, raw_key: str) -> dict[str, Any]:
        cleaned_raw = str(raw_key or "").strip()
        if not cleaned_raw:
            raise ValueError("Enter a 9-digit Connect Key.")

        norm_key = normalize_connect_key(cleaned_raw)
        if len(norm_key) != 9:
            raise ValueError("Connect Key must be a 9-digit number (e.g. 482 915 307).")
        if norm_key == self.connect_key:
            raise ValueError("Cannot connect to your own Connect Key.")

        # Fast path: direct connect if a peer with this Connect Key is already discovered on the same Wi-Fi/localhost
        for peer in self.get_active_discovered_peers():
            if normalize_connect_key(str(peer.get("connect_key", ""))) == norm_key:
                base = f"http://{peer['ip']}:{peer['port']}"
                return self._direct_connect_to_target(
                    base_url=base,
                    target_connect_key=norm_key,
                    target_ip=str(peer["ip"]),
                    target_port=int(peer["port"]),
                )

        # Cross-network path: ensure our own HTTPS tunnel is active for 2-way callbacks
        tun = self.tunnel.status()
        if not tun.get("active"):
            tun = self.tunnel.start(self.http_port)
            if not tun.get("active"):
                raise RuntimeError(
                    tun.get("error") or "Could not start local Public Internet Link needed for 2-way cross-network connection."
                )
        my_tunnel_url = str(tun.get("url", "")).strip().rstrip("/")
        self._publish_connect_key_record(force=True)

        rec = KeyRendezvousClient.lookup(norm_key)
        if not rec or not rec.get("tunnel_url"):
            raise RuntimeError(
                f"No online PC found for key {format_connect_key(norm_key)}. "
                "Make sure the other PC has enabled its Public Internet Link."
            )

        target_url = str(rec["tunnel_url"]).strip().rstrip("/")
        parsed_u = urllib.parse.urlsplit(target_url)
        target_ip = parsed_u.hostname or target_url
        target_port = parsed_u.port or (443 if parsed_u.scheme == "https" else 80)
        return self._direct_connect_to_target(
            base_url=target_url,
            target_connect_key=norm_key,
            target_ip=target_ip,
            target_port=target_port,
            target_url=target_url,
            my_peer_url=my_tunnel_url,
        )

    def receive_peer_connect_request(self, payload: dict[str, Any], caller_ip: str) -> dict[str, Any]:
        peer_id = str(payload.get("peer_id", "")).strip()
        req_id = str(payload.get("request_id", "")).strip()
        if not peer_id or not req_id:
            raise ValueError("Invalid connection request payload.")
        if peer_id == self.instance_id:
            raise ValueError("Cannot connect an instance to itself.")

        peer_port = int(payload.get("peer_port", DEFAULT_HTTP_PORT))
        reported_ip = str(payload.get("peer_ip", "")).strip()
        peer_url = str(payload.get("peer_url", "")).strip().rstrip("/")
        peer_key = normalize_connect_key(str(payload.get("connect_key", "")))
        effective_ip = caller_ip if caller_ip and not caller_ip.startswith("127.") else (reported_ip or caller_ip)

        with self.lock:
            self.incoming_requests[req_id] = {
                "request_id": req_id,
                "peer_id": peer_id,
                "connect_key": peer_key,
                "connect_key_formatted": format_connect_key(peer_key) if peer_key else "",
                "station_name": str(payload.get("station_name", "Remote-PC")),
                "role": str(payload.get("role", "technician")),
                "peer_ip": effective_ip,
                "peer_port": peer_port,
                "peer_url": peer_url,
                "requested_at": now_str(),
            }
            return {
                "ok": True,
                "station_name": self.station_name,
                "role": self.role,
                "instance_id": self.instance_id,
                "connect_key": self.connect_key,
            }

    def respond_to_connection_request(self, request_id: str, action: str) -> dict[str, Any]:
        with self.lock:
            req_info = self.incoming_requests.get(request_id)
            if not req_info:
                raise ValueError("Connection request not found or already handled.")

        peer_base = _peer_base_url({"ip": req_info["peer_ip"], "port": req_info["peer_port"], "peer_url": req_info.get("peer_url", "")})

        if action == "decline":
            url = f"{peer_base}/api/peer/connect-decline"
            try:
                http_json_request("POST", url, payload={"request_id": request_id, "peer_id": self.instance_id}, timeout=2.5)
            except Exception:
                pass
            with self.lock:
                self.incoming_requests.pop(request_id, None)
            return {"status": "declined"}

        if action != "accept":
            raise ValueError("Action must be 'accept' or 'decline'.")

        pair_token = secrets.token_hex(24)
        lan_ips = detect_lan_ips()
        my_ip = determine_outbound_ip_for_target(req_info["peer_ip"], lan_ips[0]) if not req_info.get("peer_url") else lan_ips[0]
        tun = self.tunnel.status()
        my_peer_url = str(tun.get("url", "")).strip().rstrip("/") if req_info.get("peer_url") and tun.get("active") else ""
        accept_payload = {
            "request_id": request_id,
            "peer_id": self.instance_id,
            "connect_key": self.connect_key,
            "station_name": self.station_name,
            "role": self.role,
            "peer_ip": my_ip,
            "peer_port": self.http_port,
            "peer_url": my_peer_url,
            "pair_token": pair_token,
        }
        url = f"{peer_base}/api/peer/connect-accept"
        try:
            status_code, resp = http_json_request("POST", url, payload=accept_payload, timeout=6.0)
        except Exception as exc:
            raise RuntimeError(f"Failed to notify peer PC at {peer_base} ({exc}).") from exc

        if status_code != 200 or not resp.get("ok"):
            raise RuntimeError(resp.get("error", f"Peer rejected accept callback ({status_code})."))

        with self.lock:
            self.incoming_requests.pop(request_id, None)
            self.outgoing_request = None
            peer_key = normalize_connect_key(str(req_info.get("connect_key", "")))
            peer_access = self._resolve_peer_access(
                str(req_info.get("role", "technician")),
                peer_key,
                str(req_info.get("station_name", "")),
                str(req_info.get("peer_id", "")),
            )
            self.connected_peer = {
                "peer_id": req_info["peer_id"],
                "connect_key": peer_key,
                "station_name": req_info["station_name"],
                "role": req_info["role"],
                "peer_access": peer_access,
                "ip": req_info["peer_ip"],
                "port": req_info["peer_port"],
                "peer_url": req_info.get("peer_url", ""),
                "pair_token": pair_token,
                "connected_at": now_str(),
                "last_seen": now_str(),
                "online": True,
            }
            self._persist_connected_peer()

        # Trigger immediate sync in background
        threading.Thread(target=self.sync_with_peer, daemon=True).start()
        return {"status": "connected", "connected_peer": self.public_peer_view()}

    def receive_peer_connect_accept(self, payload: dict[str, Any], caller_ip: str) -> dict[str, Any]:
        req_id = str(payload.get("request_id", "")).strip()
        pair_token = str(payload.get("pair_token", "")).strip()
        peer_id = str(payload.get("peer_id", "")).strip()
        peer_port = int(payload.get("peer_port", DEFAULT_HTTP_PORT))
        reported_ip = str(payload.get("peer_ip", "")).strip()
        peer_url = str(payload.get("peer_url", "")).strip().rstrip("/")
        peer_key = normalize_connect_key(str(payload.get("connect_key", "")))
        effective_ip = caller_ip if caller_ip and not caller_ip.startswith("127.") else (reported_ip or caller_ip)

        with self.lock:
            if not self.outgoing_request or self.outgoing_request.get("request_id") != req_id:
                raise ValueError("No matching pending outgoing connection request.")
            out_target_url = str(self.outgoing_request.get("target_url", "")).strip().rstrip("/")
            out_target_key = normalize_connect_key(str(self.outgoing_request.get("target_connect_key", "")))
            final_peer_url = peer_url or out_target_url
            final_peer_key = peer_key or out_target_key
            self.outgoing_request = None
            peer_role = str(payload.get("role", "advisor"))
            peer_name = str(payload.get("station_name", "Remote-PC"))
            peer_access = self._resolve_peer_access(peer_role, final_peer_key, peer_name, peer_id)
            self.connected_peer = {
                "peer_id": peer_id,
                "connect_key": final_peer_key,
                "station_name": peer_name,
                "role": peer_role,
                "peer_access": peer_access,
                "ip": effective_ip,
                "port": peer_port,
                "peer_url": final_peer_url,
                "pair_token": pair_token,
                "connected_at": now_str(),
                "last_seen": now_str(),
                "online": True,
            }
            self._persist_connected_peer()

        threading.Thread(target=self.sync_with_peer, daemon=True).start()
        return {"ok": True}

    def receive_peer_connect_decline(self, payload: dict[str, Any]) -> dict[str, Any]:
        req_id = str(payload.get("request_id", "")).strip()
        with self.lock:
            if self.outgoing_request and self.outgoing_request.get("request_id") == req_id:
                self.outgoing_request["status"] = "declined"
        return {"ok": True}

    def disconnect_peer(self, notify_remote: bool = True) -> None:
        with self.lock:
            peer = dict(self.connected_peer) if self.connected_peer else None
            self.connected_peer = None
            self.outgoing_request = None
            self._persist_connected_peer()

        if notify_remote and peer:
            url = f"{_peer_base_url(peer)}/api/peer/disconnect"
            try:
                http_json_request(
                    "POST",
                    url,
                    payload={"peer_id": self.instance_id},
                    headers={"X-Pair-Token": peer["pair_token"]},
                    timeout=2.0,
                )
            except Exception:
                pass

    def verify_pair_token(self, token: str | None) -> bool:
        if not token:
            return False
        with self.lock:
            if not self.connected_peer:
                return False
            return secrets.compare_digest(str(self.connected_peer.get("pair_token", "")), token)

    def public_peer_view(self) -> dict[str, Any] | None:
        with self.lock:
            if not self.connected_peer:
                return None
            pkey = normalize_connect_key(str(self.connected_peer.get("connect_key", "")))
            peer_access = str(self.connected_peer.get("peer_access") or self.connected_peer.get("role", ""))
            return {
                "peer_id": self.connected_peer["peer_id"],
                "connect_key": pkey,
                "connect_key_formatted": format_connect_key(pkey) if pkey else "",
                "station_name": self.connected_peer["station_name"],
                "role": self.connected_peer["role"],
                "peer_access": peer_access,
                "ip": self.connected_peer["ip"],
                "port": self.connected_peer["port"],
                "peer_url": self.connected_peer.get("peer_url", ""),
                "is_cross_network": bool(self.connected_peer.get("peer_url")),
                "connected_at": self.connected_peer["connected_at"],
                "last_seen": self.connected_peer["last_seen"],
                "online": bool(self.connected_peer.get("online", False)),
            }

    # ------------------------------------------------------------------
    # Utility Permission Requests, Approvals & CSV Persistence
    # ------------------------------------------------------------------
    def list_requests(self, submitted_by: str | None = None) -> list[dict[str, Any]]:
        with self._db() as conn:
            if submitted_by is not None:
                rows = conn.execute(
                    "SELECT * FROM utility_requests WHERE submitted_by = ? ORDER BY created_at DESC, rowid DESC",
                    (submitted_by,),
                ).fetchall()
            else:
                rows = conn.execute(
                    "SELECT * FROM utility_requests ORDER BY created_at DESC, rowid DESC"
                ).fetchall()
            return [dict(r) for r in rows]

    def create_utility_request(self, data: dict[str, Any], session_token: str | None = None) -> dict[str, Any]:
        session_user = self.get_session_user(session_token) if session_token else None
        effective_role = session_user.get("role", self.role) if session_user else self.role
        is_student = effective_role == "student"

        if not is_student and effective_role != "technician":
            raise ValueError("Switch role to 'Lab Technician' to submit utility requests.")

        with self.lock:
            peer = dict(self.connected_peer) if self.connected_peer else None
        if not self.cloud_mode and not is_student and not peer:
            raise ValueError("Not connected to a Lab in Charge PC. Send and accept a Wi-Fi connection request first.")

        person_name = str(data.get("person_name", "")).strip() or (session_user.get("full_name", "") if is_student and session_user else "")
        roll_number = str(data.get("roll_number", "")).strip() or (session_user.get("roll_number", "") if is_student and session_user else "")
        mobile_number = str(data.get("mobile_number", "")).strip() or (session_user.get("mobile_number", "") if is_student and session_user else "")
        advisor_name = str(data.get("advisor_name", "")).strip()
        department = str(data.get("department", "")).strip()
        in_time = str(data.get("in_time", "")).strip() or (session_user.get("in_time", "") if is_student and session_user else "")
        purpose = str(data.get("purpose", "")).strip()
        utility = str(data.get("utility", "")).strip()
        start_time = str(data.get("start_time", "")).strip()
        schedule_when = str(data.get("schedule_when", "")).strip() or (f"From {start_time}" if start_time else "")
        remarks = str(data.get("remarks", "")).strip()
        technician_note = (
            str(data.get("technician_note") or data.get("note") or data.get("comment") or "").strip()[:500]
            if not is_student
            else ""
        )

        missing: list[str] = []
        if not person_name:
            missing.append("Name of Person")
        if not roll_number:
            missing.append("Roll Number")
        if not mobile_number:
            missing.append("Mobile Number")
        if not advisor_name:
            missing.append("Advisor Name")
        if not department:
            missing.append("Department")
        if not purpose:
            missing.append("Purpose")
        if is_student and not utility:
            missing.append("Equipment")
        if is_student and not start_time:
            missing.append("Start Time")
        if utility.lower() == "others" and not remarks:
            missing.append("Remarks (specify equipment for Others)")
        if missing:
            raise ValueError(f"Mandatory fields missing: {', '.join(missing)}.")
        if any(ch.islower() for ch in roll_number):
            raise ValueError("Roll Number must be in UPPERCASE only (no lowercase letters allowed).")

        if start_time and start_time not in START_TIME_OPTIONS:
            raise ValueError(f"Invalid Start Time '{start_time}'. Choose an hourly start time from 1 AM to 8 PM.")

        request_code = f"REQ-{now_dt().strftime('%Y%m%d-%H%M%S')}-{secrets.token_hex(2).upper()}"
        created_at = now_str()
        slot_date = now_dt().strftime("%Y-%m-%d")
        initial_status = "PENDING_TECH" if is_student else "PENDING"
        record = {
            "request_code": request_code,
            "created_at": created_at,
            "person_name": person_name,
            "roll_number": roll_number,
            "mobile_number": mobile_number,
            "advisor_name": advisor_name,
            "department": department,
            "in_time": in_time,
            "purpose": purpose,
            "utility": utility,
            "start_time": start_time,
            "schedule_when": schedule_when,
            "remarks": remarks,
            "technician_note": technician_note,
            "technician_station": f"Student Portal ({session_user['username']})" if is_student and session_user else self.station_name,
            "origin_role": "student" if is_student else "technician",
            "submitted_by": session_user["username"] if session_user else "",
            "status": initial_status,
            "advisor_station": "",
            "advisor_note": "",
            "decided_at": "" if is_student else created_at,
            "filament_type": "",
            "filament_weight": "",
            "estimated_print_time": "",
            "synced_to_peer": 0,
        }

        should_book_equipment = bool(utility and utility.lower() != "others" and start_time)
        match_keys = self._equipment_match_keys(utility) if should_book_equipment else []
        with self._db() as conn:
            if should_book_equipment and match_keys:
                placeholders = ",".join("?" for _ in match_keys)
                existing_bk = conn.execute(
                    f"SELECT start_time, booked_by_name FROM equipment_bookings WHERE LOWER(equipment_name) IN ({placeholders}) AND status = 'BOOKED' LIMIT 1",
                    tuple(match_keys),
                ).fetchone()
                if existing_bk:
                    raise ValueError(
                        f"'{utility}' is currently Not Available (booked since {existing_bk['start_time']}) until the Lab Technician or Lab in Charge makes it available."
                    )

            conn.execute(
                """
                INSERT INTO utility_requests (
                    request_code, created_at, person_name, roll_number, mobile_number,
                    advisor_name, department, in_time, purpose, utility, start_time, schedule_when, remarks, technician_note, technician_station,
                    origin_role, submitted_by, status, advisor_station, advisor_note, decided_at,
                    filament_type, filament_weight, estimated_print_time, synced_to_peer
                ) VALUES (
                    :request_code, :created_at, :person_name, :roll_number, :mobile_number,
                    :advisor_name, :department, :in_time, :purpose, :utility, :start_time, :schedule_when, :remarks, :technician_note, :technician_station,
                    :origin_role, :submitted_by, :status, :advisor_station, :advisor_note, :decided_at,
                    :filament_type, :filament_weight, :estimated_print_time, :synced_to_peer
                )
                """,
                record,
            )

            if is_student and record.get("submitted_by") and mobile_number:
                conn.execute(
                    "UPDATE users SET mobile_number = ?, local_csv_synced = 0 WHERE LOWER(username) = LOWER(?) AND role = 'student' AND (mobile_number = '' OR mobile_number IS NULL)",
                    (mobile_number[:25], str(record["submitted_by"])),
                )

            if should_book_equipment:
                booking_id = f"BK-{now_dt().strftime('%Y%m%d-%H%M%S')}-{secrets.token_hex(2).upper()}"
                conn.execute(
                    """
                    INSERT INTO equipment_bookings (
                        booking_id, equipment_name, slot_date, start_time,
                        booked_by_username, booked_by_name, roll_number, request_code, status, booked_at
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'BOOKED', ?)
                    """,
                    (
                        booking_id,
                        utility,
                        slot_date,
                        start_time,
                        session_user["username"] if session_user else "technician",
                        person_name,
                        roll_number,
                        request_code,
                        created_at,
                    ),
                )

        # Auto-save local CSV when Admin/Lab Technician creates/saves a request (status == PENDING)
        if not is_student:
            self.write_approved_csv()
        else:
            self.write_students_csv()
        if should_book_equipment:
            self.write_bookings_json()

        # Push immediately to connected Lab in Charge PC ONLY if already past first-level approval (status == PENDING)
        if not is_student and peer and self.role == "technician":
            pushed = self._push_request_to_peer(record, peer)
            if pushed:
                with self._db() as conn:
                    conn.execute(
                        "UPDATE utility_requests SET synced_to_peer = 1 WHERE request_code = ?",
                        (request_code,),
                    )
                record["synced_to_peer"] = 1

        return record

    def review_student_request_as_technician(
        self,
        request_code: str,
        action: str,
        note: str = "",
        session_token: str | None = None,
        filament_type: str = "",
        filament_weight: str = "",
        estimated_print_time: str = "",
        technician_note: str = "",
    ) -> dict[str, Any]:
        """First-level approval on the Lab Technician (admin) page before forwarding to Lab in Charge."""
        session_user = self.get_session_user(session_token) if session_token else None
        effective_role = session_user.get("role", self.role) if session_user else self.role
        if effective_role != "technician":
            raise ValueError("Only the Lab Technician can perform first-level approval.")
        act = action.strip().lower()
        if act not in ("approve", "reject"):
            raise ValueError("Action must be 'approve' or 'reject'.")
        code_clean = request_code.strip()
        if not code_clean:
            raise ValueError("request_code is required.")
        tech_note_input = str(technician_note or note or "").strip()[:500]

        rejected_rec: dict[str, Any] | None = None
        updated: dict[str, Any] | None = None
        with self._db() as conn:
            row = conn.execute(
                "SELECT * FROM utility_requests WHERE request_code = ?",
                (code_clean,),
            ).fetchone()
            if not row:
                raise ValueError(f"Request '{code_clean}' not found.")
            if str(row["status"]) != "PENDING_TECH":
                raise ValueError(f"Request '{code_clean}' is not awaiting Lab Technician approval.")

            if act == "reject":
                decided_at = now_str()
                note_clean = tech_note_input or "Rejected by Lab Technician (First-Level Review)"
                conn.execute(
                    """
                    UPDATE utility_requests
                    SET status = 'REJECTED', technician_note = ?, decided_at = ?, synced_to_peer = 1
                    WHERE request_code = ?
                    """,
                    (note_clean, decided_at, code_clean),
                )
                # Release any active equipment booking tied to this rejected request
                conn.execute(
                    "UPDATE equipment_bookings SET status = 'CLOSED', closed_at = ? WHERE request_code = ? AND status = 'BOOKED'",
                    (decided_at, code_clean),
                )
                rejected_rec = dict(
                    conn.execute("SELECT * FROM utility_requests WHERE request_code = ?", (code_clean,)).fetchone()
                )
            else:
                fil_type = str(filament_type or "").strip()[:120]
                fil_weight = str(filament_weight or "").strip()[:80]
                est_time = str(estimated_print_time or "").strip()[:80]
                if _is_3d_printer_utility(str(row["utility"] or "")):
                    if not fil_type or not fil_weight or not est_time:
                        raise ValueError(
                            "For 3D Printer requests, Filament Type, Filament Weight, and Estimated Printing Time are mandatory."
                        )

                # First-level approval: promote PENDING_TECH -> PENDING so it forwards to Lab in Charge
                tech_approved_at = now_str()
                conn.execute(
                    """
                    UPDATE utility_requests
                    SET status = 'PENDING',
                        technician_note = ?,
                        filament_type = ?,
                        filament_weight = ?,
                        estimated_print_time = ?,
                        decided_at = ?,
                        synced_to_peer = 0
                    WHERE request_code = ?
                    """,
                    (tech_note_input, fil_type, fil_weight, est_time, tech_approved_at, code_clean),
                )
                updated = dict(
                    conn.execute("SELECT * FROM utility_requests WHERE request_code = ?", (code_clean,)).fetchone()
                )
                self._ensure_booking_for_request(conn, updated)

        if rejected_rec is not None:
            self.write_approved_csv()
            self.write_bookings_json()
            return rejected_rec

        assert updated is not None
        self.write_approved_csv()
        self.write_bookings_json()

        with self.lock:
            peer = dict(self.connected_peer) if self.connected_peer else None
        if peer:
            pushed = self._push_request_to_peer(updated, peer)
            if pushed:
                with self._db() as conn:
                    conn.execute(
                        "UPDATE utility_requests SET synced_to_peer = 1 WHERE request_code = ?",
                        (code_clean,),
                    )
                updated["synced_to_peer"] = 1
        return updated

    def _push_request_to_peer(self, record: dict[str, Any], peer: dict[str, Any]) -> bool:
        url = f"{_peer_base_url(peer)}/api/peer/utility-request"
        try:
            code, resp = http_json_request(
                "POST",
                url,
                payload={"request": record},
                headers={"X-Pair-Token": peer["pair_token"]},
                timeout=3.5,
            )
            return code == 200 and bool(resp.get("ok"))
        except Exception:
            return False

    def receive_peer_utility_request(self, record: dict[str, Any]) -> None:
        req_code = str(record.get("request_code", "")).strip()
        if not req_code:
            raise ValueError("Missing request_code.")

        with self._db() as conn:
            existing = conn.execute(
                "SELECT status FROM utility_requests WHERE request_code = ?", (req_code,)
            ).fetchone()
            if existing is None:
                conn.execute(
                    """
                    INSERT INTO utility_requests (
                        request_code, created_at, person_name, roll_number, mobile_number,
                        advisor_name, department, in_time, purpose, utility, start_time, schedule_when, remarks, technician_note, technician_station,
                        origin_role, submitted_by, status, advisor_station, advisor_note, decided_at,
                        filament_type, filament_weight, estimated_print_time, synced_to_peer
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 1)
                    """,
                    (
                        req_code,
                        str(record.get("created_at", now_str())),
                        str(record.get("person_name", "")),
                        str(record.get("roll_number", "")),
                        str(record.get("mobile_number", "")),
                        str(record.get("advisor_name", "")),
                        str(record.get("department", "")),
                        str(record.get("in_time", "")),
                        str(record.get("purpose", "")),
                        str(record.get("utility", "")),
                        str(record.get("start_time", "")),
                        str(record.get("schedule_when", "")),
                        str(record.get("remarks", "")),
                        str(record.get("technician_note", "")),
                        str(record.get("technician_station", "")),
                        "peer",
                        str(record.get("submitted_by", "")),
                        str(record.get("status", "PENDING")),
                        str(record.get("advisor_station", "")),
                        str(record.get("advisor_note", "")),
                        str(record.get("decided_at", "")),
                        str(record.get("filament_type", "")),
                        str(record.get("filament_weight", "")),
                        str(record.get("estimated_print_time", "")),
                    ),
                )
        self.write_approved_csv()

    def decide_utility_request(
        self,
        request_code: str,
        decision: str,
        advisor_note: str = "",
        session_token: str | None = None,
    ) -> dict[str, Any]:
        session_user = self.get_session_user(session_token) if session_token else None
        effective_role = session_user.get("role", self.role) if session_user else self.role
        if effective_role != "advisor":
            raise ValueError("Switch role to 'Lab in Charge' to approve or reject requests.")
        decision_upper = decision.strip().upper()
        if decision_upper not in ("APPROVED", "REJECTED"):
            raise ValueError("Decision must be APPROVED or REJECTED.")

        decided_at = now_str()
        note_clean = advisor_note.strip()

        with self._db() as conn:
            row = conn.execute(
                "SELECT * FROM utility_requests WHERE request_code = ?", (request_code,)
            ).fetchone()
            if not row:
                raise ValueError(f"Request '{request_code}' not found.")

            conn.execute(
                """
                UPDATE utility_requests
                SET status = ?, advisor_station = ?, advisor_note = ?, decided_at = ?, synced_to_peer = 0
                WHERE request_code = ?
                """,
                (decision_upper, self.station_name, note_clean, decided_at, request_code),
            )
            updated = dict(
                conn.execute(
                    "SELECT * FROM utility_requests WHERE request_code = ?", (request_code,)
                ).fetchone()
            )
            if decision_upper == "APPROVED":
                self._ensure_booking_for_request(conn, updated)
            elif decision_upper == "REJECTED":
                conn.execute(
                    "UPDATE equipment_bookings SET status = 'CLOSED', closed_at = ? WHERE request_code = ? AND status = 'BOOKED'",
                    (decided_at, request_code),
                )

        with self.lock:
            peer = dict(self.connected_peer) if self.connected_peer else None

        self.write_approved_csv()
        self.write_bookings_json()

        if peer:
            pushed = self._push_decision_to_peer(updated, peer)
            if pushed:
                with self._db() as conn:
                    conn.execute(
                        "UPDATE utility_requests SET synced_to_peer = 1 WHERE request_code = ?",
                        (request_code,),
                    )
                updated["synced_to_peer"] = 1

        return updated

    def _push_decision_to_peer(self, updated: dict[str, Any], peer: dict[str, Any]) -> bool:
        url = f"{_peer_base_url(peer)}/api/peer/utility-decision"
        try:
            code, resp = http_json_request(
                "POST",
                url,
                payload={"decision": updated},
                headers={"X-Pair-Token": peer["pair_token"]},
                timeout=3.5,
            )
            return code == 200 and bool(resp.get("ok"))
        except Exception:
            return False

    def receive_peer_utility_decision(self, decision_data: dict[str, Any]) -> None:
        req_code = str(decision_data.get("request_code", "")).strip()
        status = str(decision_data.get("status", "")).strip().upper()
        if not req_code or status not in ("APPROVED", "REJECTED"):
            raise ValueError("Invalid decision payload.")

        with self._db() as conn:
            existing = conn.execute(
                "SELECT request_code FROM utility_requests WHERE request_code = ?", (req_code,)
            ).fetchone()
            if existing:
                conn.execute(
                    """
                    UPDATE utility_requests
                    SET status = ?, advisor_station = ?, advisor_note = ?, decided_at = ?,
                        technician_note = COALESCE(NULLIF(?, ''), technician_note),
                        synced_to_peer = 1
                    WHERE request_code = ?
                    """,
                    (
                        status,
                        str(decision_data.get("advisor_station", "")),
                        str(decision_data.get("advisor_note", "")),
                        str(decision_data.get("decided_at", now_str())),
                        str(decision_data.get("technician_note", "")),
                        req_code,
                    ),
                )
            else:
                conn.execute(
                    """
                    INSERT INTO utility_requests (
                        request_code, created_at, person_name, roll_number, mobile_number,
                        advisor_name, department, in_time, purpose, utility, start_time, schedule_when, remarks, technician_note, technician_station,
                        origin_role, submitted_by, status, advisor_station, advisor_note, decided_at,
                        filament_type, filament_weight, estimated_print_time, synced_to_peer
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'technician', ?, ?, ?, ?, ?, ?, ?, ?, 1)
                    """,
                    (
                        req_code,
                        str(decision_data.get("created_at", now_str())),
                        str(decision_data.get("person_name", "")),
                        str(decision_data.get("roll_number", "")),
                        str(decision_data.get("mobile_number", "")),
                        str(decision_data.get("advisor_name", "")),
                        str(decision_data.get("department", "")),
                        str(decision_data.get("in_time", "")),
                        str(decision_data.get("purpose", "")),
                        str(decision_data.get("utility", "")),
                        str(decision_data.get("start_time", "")),
                        str(decision_data.get("schedule_when", "")),
                        str(decision_data.get("remarks", "")),
                        str(decision_data.get("technician_note", "")),
                        str(decision_data.get("technician_station", "")),
                        str(decision_data.get("submitted_by", "")),
                        status,
                        str(decision_data.get("advisor_station", "")),
                        str(decision_data.get("advisor_note", "")),
                        str(decision_data.get("decided_at", now_str())),
                        str(decision_data.get("filament_type", "")),
                        str(decision_data.get("filament_weight", "")),
                        str(decision_data.get("estimated_print_time", "")),
                    ),
                )

        # Save to CSV automatically on both Lab Technician and Lab in Charge PCs
        self.write_approved_csv()

    def _approved_request_dicts(self) -> list[dict[str, str]]:
        with self._db() as conn:
            rows = conn.execute(
                "SELECT * FROM utility_requests WHERE status IN ('PENDING', 'APPROVED') ORDER BY created_at ASC, decided_at ASC"
            ).fetchall()
        out: list[dict[str, str]] = []
        for r in rows:
            keys = set(r.keys())
            out.append(
                {
                    "request_code": str(r["request_code"] or ""),
                    "status": str(r["status"] or ""),
                    "approved_at": str(r["decided_at"] or ""),
                    "created_at": str(r["created_at"] or ""),
                    "person_name": str(r["person_name"] or ""),
                    "roll_number": str(r["roll_number"] or ""),
                    "mobile_number": str(r["mobile_number"] or ""),
                    "advisor_name": str(r["advisor_name"] or ""),
                    "department": str(r["department"] or ""),
                    "in_time": str(r["in_time"] or "") if "in_time" in keys else "",
                    "purpose": str(r["purpose"] or ""),
                    "utility": str(r["utility"] or ""),
                    "start_time": str(r["start_time"] or "") if "start_time" in keys else "",
                    "schedule_when": str(r["schedule_when"] or ""),
                    "remarks": str(r["remarks"] or ""),
                    "technician_note": str(r["technician_note"] or "") if "technician_note" in keys else "",
                    "filament_type": str(r["filament_type"] or "") if "filament_type" in keys else "",
                    "filament_weight": str(r["filament_weight"] or "") if "filament_weight" in keys else "",
                    "estimated_print_time": str(r["estimated_print_time"] or "") if "estimated_print_time" in keys else "",
                    "technician_station": str(r["technician_station"] or ""),
                    "advisor_station": str(r["advisor_station"] or ""),
                    "advisor_note": str(r["advisor_note"] or ""),
                }
            )
        return out

    def build_approved_csv_bytes(self) -> bytes:
        rows = self._approved_request_dicts()
        return self.csv_manager.serialize_records(CSV_COLUMNS, rows)

    def clear_requests_and_csv(self, notify_peer: bool = True) -> dict[str, Any]:
        with self._db() as conn:
            cur = conn.execute("DELETE FROM utility_requests")
            deleted_count = int(cur.rowcount or 0)

        csv_removed = False
        with self.csv_lock:
            if self.csv_path.exists():
                try:
                    self.csv_path.unlink()
                    csv_removed = True
                except OSError:
                    pass

        if notify_peer:
            with self.lock:
                peer = dict(self.connected_peer) if self.connected_peer else None
            if peer:
                try:
                    http_json_request(
                        "POST",
                        f"{_peer_base_url(peer)}/api/peer/clear-requests",
                        payload={"peer_id": self.instance_id},
                        headers={"X-Pair-Token": peer["pair_token"]},
                        timeout=3.0,
                    )
                except Exception:
                    pass

        return {"deleted_requests": deleted_count, "csv_removed": csv_removed}

    def write_approved_csv(self) -> Path:
        rows = self._approved_request_dicts()
        with self._db() as conn:
            rej_rows = conn.execute(
                "SELECT request_code FROM utility_requests WHERE status = 'REJECTED'"
            ).fetchall()
        rejected_codes = {str(r["request_code"] or "").strip() for r in rej_rows if str(r["request_code"] or "").strip()}
        merged_rows = self.csv_manager.merge_approved_requests(rows, exclude_keys=rejected_codes)
        csv_bytes = self.csv_manager.serialize_records(CSV_COLUMNS, merged_rows)
        with self.csv_lock:
            if self.csv_path.resolve() != self.csv_manager.approved_csv_path.resolve():
                if self.csv_path.exists() and not merged_rows:
                    return self.csv_path
                self.csv_path.parent.mkdir(parents=True, exist_ok=True)
                tmp_path = self.csv_path.with_suffix(".csv.tmp")
                tmp_path.write_bytes(csv_bytes)
                tmp_path.replace(self.csv_path)
        return self.csv_path

    def _student_csv_dicts(self) -> list[dict[str, str]]:
        students = self.list_registered_students()
        all_requests = self.list_requests()

        reqs_by_email: dict[str, list[dict[str, Any]]] = {}
        reqs_by_roll: dict[str, list[dict[str, Any]]] = {}
        for req in all_requests:
            sub = str(req.get("submitted_by", "") or "").strip().lower()
            if sub:
                reqs_by_email.setdefault(sub, []).append(req)
            else:
                roll = str(req.get("roll_number", "") or "").strip().lower()
                if roll:
                    reqs_by_roll.setdefault(roll, []).append(req)

        out: list[dict[str, str]] = []
        for stu in students:
            email_key = str(stu.get("username", "") or "").strip().lower()
            roll_key = str(stu.get("roll_number", "") or "").strip().lower()
            stu_reqs = list(reqs_by_email.get(email_key, []))
            if roll_key and roll_key in reqs_by_roll:
                stu_reqs.extend(reqs_by_roll[roll_key])
                stu_reqs.sort(key=lambda r: str(r.get("created_at", "")), reverse=True)

            approved_count = sum(1 for r in stu_reqs if r.get("status") == "APPROVED")
            pending_count = sum(1 for r in stu_reqs if r.get("status") in ("PENDING_TECH", "PENDING"))
            rejected_count = sum(1 for r in stu_reqs if r.get("status") == "REJECTED")
            applied_utilities = ", ".join(
                dict.fromkeys(
                    str(r.get("utility", "") or "").strip()
                    for r in stu_reqs
                    if str(r.get("utility", "") or "").strip()
                )
            )
            latest_request_id = str(stu_reqs[0].get("request_code", "") or "") if stu_reqs else ""
            out.append(
                {
                    "Full Name": str(stu.get("full_name", "") or ""),
                    "Amrita Email": str(stu.get("username", "") or ""),
                    "Roll Number": str(stu.get("roll_number", "") or ""),
                    "Mobile Number": str(stu.get("mobile_number", "") or ""),
                    "Registered Date": str(stu.get("created_at", "") or ""),
                    "Account Status": str(stu.get("account_status", "Active") or "Active"),
                    "Recovery PIN Configured": "Yes" if stu.get("has_recovery_pin") else "No",
                    "Password": str(stu.get("password_plain", "") or ""),
                    "Recovery Key / PIN": str(stu.get("recovery_pin_plain", "") or ""),
                    "Reset OTP / PIN": str(stu.get("reset_otp", "") or ""),
                    "Total Applications": str(len(stu_reqs)),
                    "Approved": str(approved_count),
                    "Pending": str(pending_count),
                    "Rejected": str(rejected_count),
                    "Applied Utilities": applied_utilities,
                    "Latest Request ID": latest_request_id,
                }
            )
        return out

    def _get_deleted_student_emails(self) -> list[str]:
        raw = self._get_setting("deleted_student_emails") or "[]"
        try:
            items = json.loads(raw) if raw else []
        except Exception:
            items = []
        if not isinstance(items, list):
            return []
        return sorted({str(e).strip().lower() for e in items if str(e).strip()})

    def _add_deleted_student_emails(self, emails: list[str]) -> list[str]:
        existing = set(self._get_deleted_student_emails())
        for e in emails:
            norm = str(e or "").strip().lower()
            if norm:
                existing.add(norm)
        updated = sorted(existing)
        self._set_setting("deleted_student_emails", json.dumps(updated))
        return updated

    def _remove_deleted_student_email(self, email: str) -> None:
        norm = str(email or "").strip().lower()
        if not norm:
            return
        existing = set(self._get_deleted_student_emails())
        if norm in existing:
            existing.discard(norm)
            self._set_setting("deleted_student_emails", json.dumps(sorted(existing)))

    def delete_registered_students(self, emails: list[str]) -> dict[str, Any]:
        cleaned = sorted({str(e or "").strip().lower() for e in (emails or []) if str(e or "").strip()})
        if not cleaned:
            raise ValueError("Please select at least one registered student to delete.")

        deleted: list[str] = []
        with self._db() as conn:
            for email in cleaned:
                cur = conn.execute(
                    "DELETE FROM users WHERE LOWER(username) = LOWER(?) AND role = 'student'",
                    (email,),
                )
                if int(cur.rowcount or 0) > 0:
                    deleted.append(email)
                    conn.execute("DELETE FROM password_reset_otps WHERE LOWER(email) = LOWER(?)", (email,))

        if not deleted:
            raise ValueError("No matching registered student accounts were found to delete.")

        deleted_set = set(deleted)
        with self.lock:
            stale_tokens = [
                t for t, info in self.sessions.items()
                if str(info.get("role", "")) == "student" and str(info.get("username", "")).strip().lower() in deleted_set
            ]
            for t in stale_tokens:
                self.sessions.pop(t, None)

        self._add_deleted_student_emails(deleted)
        self.write_students_csv()
        return {"deleted_count": len(deleted), "deleted_emails": deleted}

    def write_students_csv(self) -> Path:
        rows = self._student_csv_dicts()
        deleted_set = set(self._get_deleted_student_emails())
        self.csv_manager.merge_registered_students(rows, exclude_keys=deleted_set or None)
        return self.csv_manager.students_csv_path

    def write_bookings_json(self) -> Path:
        rows = self.list_all_bookings()
        custom_json = self.csv_path.parent / "equipment_bookings.json"
        same_path = custom_json.resolve() == self.csv_manager.bookings_json_path.resolve()
        merged_rows = self.csv_manager.merge_equipment_bookings(
            rows,
            extra_read_path=None if same_path else custom_json,
        )
        json_bytes = self.csv_manager.serialize_bookings(merged_rows)
        with self.csv_lock:
            if not same_path:
                if custom_json.exists() and not merged_rows:
                    return custom_json
                custom_json.parent.mkdir(parents=True, exist_ok=True)
                tmp_path = custom_json.with_suffix(".json.tmp")
                tmp_path.write_bytes(json_bytes)
                tmp_path.replace(custom_json)
        return custom_json

    def _recover_from_permanent_csvs(self) -> dict[str, int]:
        """Restore historical students, requests, and equipment bookings from permanent files into SQLite on startup."""
        students = self.csv_manager.read_registered_students()
        requests = self.csv_manager.read_approved_requests()
        custom_json = self.csv_path.parent / "equipment_bookings.json"
        if custom_json.exists() and custom_json.resolve() != self.csv_manager.bookings_json_path.resolve():
            self.csv_manager.merge_equipment_bookings([], extra_read_path=custom_json)
        bookings = self.csv_manager.read_equipment_bookings()
        recovered_students = 0
        recovered_requests = 0
        recovered_bookings = 0

        if not students and not requests and not bookings:
            return {"recovered_students": 0, "recovered_requests": 0, "recovered_bookings": 0}

        with self._db() as conn:
            for s in students:
                email = str(s.get("Amrita Email", "") or "").strip().lower()
                if not email:
                    continue
                exists = conn.execute(
                    "SELECT 1 FROM users WHERE LOWER(username) = LOWER(?)", (email,)
                ).fetchone()
                if exists:
                    continue
                csv_pwd = str(s.get("Password", "") or "")
                csv_pin = str(s.get("Recovery Key / PIN", "") or "").strip()
                salt_hex, hash_hex = _hash_password(csv_pwd if csv_pwd else secrets.token_hex(12))
                rec_pin_hash = _hash_recovery_pin(csv_pin) if csv_pin else ""
                reg_date = str(s.get("Registered Date", "") or "") or now_str()
                conn.execute(
                    """
                    INSERT OR IGNORE INTO users (
                        username, role, salt_hex, hash_hex, full_name, roll_number, mobile_number,
                        in_time, recovery_pin_hash, password_plain, recovery_pin_plain, created_at, account_status, updated_at, local_csv_synced
                    ) VALUES (?, 'student', ?, ?, ?, ?, ?, '', ?, ?, ?, ?, ?, ?, 1)
                    """,
                    (
                        email,
                        salt_hex,
                        hash_hex,
                        str(s.get("Full Name", "") or "")[:80],
                        str(s.get("Roll Number", "") or "")[:40],
                        str(s.get("Mobile Number", "") or "")[:25],
                        rec_pin_hash,
                        csv_pwd,
                        csv_pin[:40],
                        reg_date,
                        str(s.get("Account Status", "Active") or "Active"),
                        reg_date,
                    ),
                )
                recovered_students += 1

            for r in requests:
                req_code = str(r.get("request_code", "") or "").strip()
                if not req_code:
                    continue
                exists = conn.execute(
                    "SELECT 1 FROM utility_requests WHERE request_code = ?", (req_code,)
                ).fetchone()
                if exists:
                    continue
                status_val = str(r.get("status", "APPROVED") or "APPROVED").strip().upper()
                if status_val not in ("PENDING_TECH", "PENDING", "APPROVED", "REJECTED"):
                    status_val = "APPROVED"
                conn.execute(
                    """
                    INSERT OR IGNORE INTO utility_requests (
                        request_code, created_at, person_name, roll_number, mobile_number,
                        advisor_name, department, in_time, purpose, utility, start_time, schedule_when,
                        remarks, technician_note, technician_station, origin_role, submitted_by,
                        status, advisor_station, advisor_note, decided_at,
                        filament_type, filament_weight, estimated_print_time, synced_to_peer, local_csv_synced
                    ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'csv_recovery', '', ?, ?, ?, ?, ?, ?, ?, 1, 1)
                    """,
                    (
                        req_code,
                        str(r.get("created_at", "") or now_str()),
                        str(r.get("person_name", "") or ""),
                        str(r.get("roll_number", "") or ""),
                        str(r.get("mobile_number", "") or ""),
                        str(r.get("advisor_name", "") or ""),
                        str(r.get("department", "") or ""),
                        str(r.get("in_time", "") or ""),
                        str(r.get("purpose", "") or ""),
                        str(r.get("utility", "") or ""),
                        str(r.get("start_time", "") or ""),
                        str(r.get("schedule_when", "") or ""),
                        str(r.get("remarks", "") or ""),
                        str(r.get("technician_note", "") or ""),
                        str(r.get("technician_station", "") or ""),
                        status_val,
                        str(r.get("advisor_station", "") or ""),
                        str(r.get("advisor_note", "") or ""),
                        str(r.get("approved_at", "") or ""),
                        str(r.get("filament_type", "") or ""),
                        str(r.get("filament_weight", "") or ""),
                        str(r.get("estimated_print_time", "") or ""),
                    ),
                )
                recovered_requests += 1

            for b in bookings:
                bid = str(b.get("booking_id", "") or "").strip()
                if not bid:
                    continue
                status_val = str(b.get("status", "BOOKED") or "BOOKED").strip().upper()
                norm_status = "CLOSED" if status_val == "CLOSED" else "BOOKED"
                closed_at_val = str(b.get("closed_at", "") or "")
                existing_bk = conn.execute(
                    "SELECT status FROM equipment_bookings WHERE booking_id = ?",
                    (bid,),
                ).fetchone()
                if existing_bk is None:
                    conn.execute(
                        """
                        INSERT OR IGNORE INTO equipment_bookings (
                            booking_id, equipment_name, slot_date, start_time,
                            booked_by_username, booked_by_name, roll_number, request_code,
                            status, booked_at, closed_at
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            bid,
                            str(b.get("equipment_name", "") or ""),
                            str(b.get("slot_date", "") or ""),
                            str(b.get("start_time", "") or ""),
                            str(b.get("booked_by_username", "") or ""),
                            str(b.get("booked_by_name", "") or ""),
                            str(b.get("roll_number", "") or ""),
                            str(b.get("request_code", "") or ""),
                            norm_status,
                            str(b.get("booked_at", "") or now_str()),
                            closed_at_val,
                        ),
                    )
                    recovered_bookings += 1
                elif str(existing_bk["status"] or "").upper() == "BOOKED" and norm_status == "CLOSED":
                    conn.execute(
                        "UPDATE equipment_bookings SET status = 'CLOSED', closed_at = ? WHERE booking_id = ?",
                        (closed_at_val or now_str(), bid),
                    )
                    recovered_bookings += 1

        return {
            "recovered_students": recovered_students,
            "recovered_requests": recovered_requests,
            "recovered_bookings": recovered_bookings,
        }

    def build_sync_pull_payload(self) -> dict[str, Any]:
        students = self._student_csv_dicts()
        requests = self._approved_request_dicts()
        bookings = self.list_all_bookings()
        with self._db() as conn:
            pending_req_rows = conn.execute(
                "SELECT request_code FROM utility_requests WHERE status IN ('PENDING', 'APPROVED') AND local_csv_synced = 0"
            ).fetchall()
            pending_stu_rows = conn.execute(
                "SELECT username FROM users WHERE role = 'student' AND local_csv_synced = 0"
            ).fetchall()
        return {
            "ok": True,
            "boot_id": self.boot_id,
            "durable_queue_configured": bool(self._pg_store is not None),
            "students": students,
            "requests": requests,
            "bookings": bookings,
            "pending_request_codes": [str(r["request_code"]) for r in pending_req_rows],
            "pending_student_emails": [str(r["username"]).lower() for r in pending_stu_rows],
            "deleted_student_emails": self._get_deleted_student_emails(),
        }

    def acknowledge_sync(self, request_codes: list[str], student_emails: list[str]) -> dict[str, int]:
        req_count = 0
        stu_count = 0
        with self._db() as conn:
            for code in request_codes:
                c = str(code or "").strip()
                if c:
                    cur = conn.execute(
                        "UPDATE utility_requests SET local_csv_synced = 1 WHERE request_code = ?",
                        (c,),
                    )
                    req_count += int(cur.rowcount or 0)
            for email in student_emails:
                e = str(email or "").strip().lower()
                if e:
                    cur = conn.execute(
                        "UPDATE users SET local_csv_synced = 1 WHERE LOWER(username) = ?",
                        (e,),
                    )
                    stu_count += int(cur.rowcount or 0)
        self._last_cloud_ack_at = now_str()
        return {"acked_requests": req_count, "acked_students": stu_count}

    def push_recovery_from_csv_payload(
        self,
        students: list[dict[str, Any]],
        requests: list[dict[str, Any]],
        bookings: list[dict[str, Any]] | None = None,
    ) -> dict[str, int]:
        deleted_set = set(self._get_deleted_student_emails())
        if students:
            filtered_students = [
                s for s in students
                if str(s.get("Amrita Email", "") or "").strip().lower() not in deleted_set
            ]
            if filtered_students or deleted_set:
                self.csv_manager.merge_registered_students(filtered_students, exclude_keys=deleted_set or None)
        if requests:
            self.csv_manager.merge_approved_requests(requests)
        if bookings:
            self.csv_manager.merge_equipment_bookings(bookings)
        return self._recover_from_permanent_csvs()

    def get_sync_and_storage_status(self) -> dict[str, Any]:
        agent_st = self.sync_agent.get_status()
        with self._db() as conn:
            pending_req = conn.execute(
                "SELECT COUNT(*) FROM utility_requests WHERE status IN ('PENDING', 'APPROVED') AND local_csv_synced = 0"
            ).fetchone()[0]
            pending_stu = conn.execute(
                "SELECT COUNT(*) FROM users WHERE role = 'student' AND local_csv_synced = 0"
            ).fetchone()[0]
            total_stu = conn.execute("SELECT COUNT(*) FROM users WHERE role = 'student'").fetchone()[0]
            total_req = conn.execute("SELECT COUNT(*) FROM utility_requests").fetchone()[0]
        if self.cloud_mode:
            agent_st["pending_count"] = int(pending_req) + int(pending_stu)
            agent_st["student_count"] = max(int(total_stu), int(agent_st.get("student_count", 0)))
            agent_st["total_requests"] = max(int(total_req), int(agent_st.get("approved_count", 0)))
            agent_st["durable_queue_configured"] = bool(self._pg_store is not None)
            if self._last_cloud_ack_at:
                agent_st["connected"] = True
                agent_st["last_sync_at"] = self._last_cloud_ack_at
        else:
            agent_st["total_requests"] = max(int(total_req), int(agent_st.get("approved_count", 0)))
            agent_st["durable_queue_configured"] = True
        return agent_st

    def build_students_csv_bytes(self) -> bytes:
        students = self.list_registered_students()
        all_requests = self.list_requests()

        reqs_by_email: dict[str, list[dict[str, Any]]] = {}
        reqs_by_roll: dict[str, list[dict[str, Any]]] = {}
        for req in all_requests:
            sub = str(req.get("submitted_by", "") or "").strip().lower()
            if sub:
                reqs_by_email.setdefault(sub, []).append(req)
            else:
                roll = str(req.get("roll_number", "") or "").strip().lower()
                if roll:
                    reqs_by_roll.setdefault(roll, []).append(req)

        buf = io.StringIO(newline="")
        writer = csv.DictWriter(buf, fieldnames=STUDENT_CSV_COLUMNS)
        writer.writeheader()
        for stu in students:
            email_key = str(stu.get("username", "") or "").strip().lower()
            roll_key = str(stu.get("roll_number", "") or "").strip().lower()
            stu_reqs = list(reqs_by_email.get(email_key, []))
            if roll_key and roll_key in reqs_by_roll:
                stu_reqs.extend(reqs_by_roll[roll_key])
                stu_reqs.sort(key=lambda r: str(r.get("created_at", "")), reverse=True)

            approved_count = sum(1 for r in stu_reqs if r.get("status") == "APPROVED")
            pending_count = sum(1 for r in stu_reqs if r.get("status") in ("PENDING_TECH", "PENDING"))
            rejected_count = sum(1 for r in stu_reqs if r.get("status") == "REJECTED")
            applied_utilities = ", ".join(
                dict.fromkeys(
                    str(r.get("utility", "") or "").strip()
                    for r in stu_reqs
                    if str(r.get("utility", "") or "").strip()
                )
            )
            latest_request_id = str(stu_reqs[0].get("request_code", "") or "") if stu_reqs else ""

            writer.writerow(
                {
                    "Full Name": stu.get("full_name", ""),
                    "Amrita Email": stu.get("username", ""),
                    "Roll Number": stu.get("roll_number", ""),
                    "Mobile Number": stu.get("mobile_number", ""),
                    "Registered Date": stu.get("created_at", ""),
                    "Account Status": stu.get("account_status", "Active"),
                    "Recovery PIN Configured": "Yes" if stu.get("has_recovery_pin") else "No",
                    "Password": stu.get("password_plain", ""),
                    "Recovery Key / PIN": stu.get("recovery_pin_plain", ""),
                    "Reset OTP / PIN": stu.get("reset_otp", ""),
                    "Total Applications": len(stu_reqs),
                    "Approved": approved_count,
                    "Pending": pending_count,
                    "Rejected": rejected_count,
                    "Applied Utilities": applied_utilities,
                    "Latest Request ID": latest_request_id,
                }
            )
        return buf.getvalue().encode("utf-8-sig")

    def build_all_requests_csv_bytes(self) -> bytes:
        rows = self.list_requests()
        buf = io.StringIO(newline="")
        writer = csv.DictWriter(buf, fieldnames=ALL_REQUESTS_CSV_COLUMNS)
        writer.writeheader()
        for r in rows:
            writer.writerow(
                {
                    "Request ID": r.get("request_code", ""),
                    "Status": r.get("status", ""),
                    "Created At": r.get("created_at", ""),
                    "Decided At": r.get("decided_at", ""),
                    "Person Name": r.get("person_name", ""),
                    "Roll Number": r.get("roll_number", ""),
                    "Mobile Number": r.get("mobile_number", ""),
                    "Department": r.get("department", ""),
                    "Advisor Name": r.get("advisor_name", ""),
                    "Utility": r.get("utility", ""),
                    "In Time": r.get("in_time", ""),
                    "Start Time": r.get("start_time", ""),
                    "Schedule": r.get("schedule_when", ""),
                    "Purpose": r.get("purpose", ""),
                    "Remarks": r.get("remarks", ""),
                    "Technician Note": r.get("technician_note", ""),
                    "Filament Type": r.get("filament_type", ""),
                    "Filament Weight": r.get("filament_weight", ""),
                    "Estimated Print Time": r.get("estimated_print_time", ""),
                    "Technician Station": r.get("technician_station", ""),
                    "Advisor Station": r.get("advisor_station", ""),
                    "Advisor Note": r.get("advisor_note", ""),
                }
            )
        return buf.getvalue().encode("utf-8-sig")

    def _fetch_peer_csv_bytes(self, peer_path: str) -> bytes | None:
        with self.lock:
            peer = dict(self.connected_peer) if self.connected_peer else None
        if not peer:
            return None
        url = f"{_peer_base_url(peer)}{peer_path}"
        req = urllib.request.Request(
            url,
            headers={"X-Pair-Token": peer["pair_token"]},
            method="GET",
        )
        try:
            with urllib.request.urlopen(req, timeout=3.5) as resp:
                if resp.status == 200:
                    return resp.read()
        except Exception:
            pass
        return None

    def export_csv_bytes(self) -> bytes:
        self.write_approved_csv()
        if self.cloud_mode or self.role == "technician":
            return self.csv_path.read_bytes()

        # Lab in Charge role: fetch live CSV directly from connected Lab Technician PC if reachable
        peer_bytes = self._fetch_peer_csv_bytes("/api/peer/csv-export")
        if peer_bytes is not None:
            return peer_bytes

        return self.csv_path.read_bytes()

    def export_students_csv_bytes(self) -> bytes:
        if not self.cloud_mode and self.role != "technician":
            peer_bytes = self._fetch_peer_csv_bytes("/api/peer/students-export")
            if peer_bytes is not None:
                return peer_bytes
        return self.build_students_csv_bytes()

    def export_all_requests_csv_bytes(self) -> bytes:
        if not self.cloud_mode and self.role != "technician":
            peer_bytes = self._fetch_peer_csv_bytes("/api/peer/requests-export")
            if peer_bytes is not None:
                return peer_bytes
        return self.build_all_requests_csv_bytes()

    # ------------------------------------------------------------------
    # Background Sync, Heartbeat & LAN Discovery Threads
    # ------------------------------------------------------------------
    def sync_with_peer(self) -> None:
        with self.lock:
            peer = dict(self.connected_peer) if self.connected_peer else None
        if not peer:
            return

        # Ping peer & exchange metadata
        url = f"{_peer_base_url(peer)}/api/peer/heartbeat"
        try:
            code, resp = http_json_request(
                "POST",
                url,
                payload={"station_name": self.station_name, "role": self.role},
                headers={"X-Pair-Token": peer["pair_token"]},
                timeout=2.5,
            )
            if code == 200 and resp.get("ok"):
                with self.lock:
                    if self.connected_peer and self.connected_peer.get("peer_id") == peer["peer_id"]:
                        self.connected_peer["online"] = True
                        self.connected_peer["last_seen"] = now_str()
                        self.connected_peer["station_name"] = str(
                            resp.get("station_name", self.connected_peer["station_name"])
                        )
                        self.connected_peer["role"] = str(resp.get("role", self.connected_peer["role"]))
            elif code in (401, 403):
                # Remote peer unpaired
                self.disconnect_peer(notify_remote=False)
                return
            else:
                with self.lock:
                    if self.connected_peer:
                        self.connected_peer["online"] = False
                return
        except Exception:
            with self.lock:
                if self.connected_peer:
                    self.connected_peer["online"] = False
            return

        # Reconcile any unsynced requests or decisions
        with self._db() as conn:
            unsynced = [
                dict(r)
                for r in conn.execute(
                    "SELECT * FROM utility_requests WHERE synced_to_peer = 0"
                ).fetchall()
            ]

        any_synced = False
        for row in unsynced:
            ok = False
            if row["status"] == "PENDING" and self.role == "technician":
                ok = self._push_request_to_peer(row, peer)
            elif row["status"] in ("APPROVED", "REJECTED") and self.role == "advisor":
                ok = self._push_decision_to_peer(row, peer)
            if ok:
                any_synced = True
                with self._db() as conn:
                    conn.execute(
                        "UPDATE utility_requests SET synced_to_peer = 1 WHERE request_code = ?",
                        (row["request_code"],),
                    )
        if any_synced:
            self.write_approved_csv()

    def list_registered_students(self) -> list[dict[str, Any]]:
        now_ts = time.time()
        with self._db() as conn:
            rows = conn.execute(
                """
                SELECT u.username, u.full_name, u.roll_number, u.mobile_number,
                       COALESCE(NULLIF(u.created_at, ''), u.updated_at) AS created_at,
                       COALESCE(NULLIF(u.account_status, ''), 'Active') AS account_status,
                       u.recovery_pin_hash,
                       u.password_plain,
                       u.recovery_pin_plain,
                       CASE WHEN p.otp_plain IS NOT NULL AND p.otp_plain != '' AND p.expires_at > ? AND p.attempts < 5
                            THEN p.otp_plain ELSE '' END AS reset_otp
                FROM users u
                LEFT JOIN password_reset_otps p ON LOWER(p.email) = LOWER(u.username)
                WHERE u.role = 'student'
                ORDER BY COALESCE(NULLIF(u.created_at, ''), u.updated_at) DESC, u.rowid DESC
                """,
                (now_ts,),
            ).fetchall()
        return [
            {
                "username": str(r["username"]),
                "full_name": str(r["full_name"] or ""),
                "roll_number": str(r["roll_number"] or ""),
                "mobile_number": str(r["mobile_number"] or ""),
                "created_at": str(r["created_at"] or ""),
                "account_status": str(r["account_status"] or "Active"),
                "has_recovery_pin": bool(str(r["recovery_pin_hash"] or "").strip()),
                "password_plain": str(r["password_plain"] or ""),
                "recovery_pin_plain": str(r["recovery_pin_plain"] or ""),
                "reset_otp": str(r["reset_otp"] or ""),
            }
            for r in rows
        ]

    @staticmethod
    def _build_pending_notifications(active_role: str, requests_list: list[dict[str, Any]]) -> list[dict[str, Any]]:
        if active_role not in ("technician", "advisor"):
            return []
        target_status = "PENDING_TECH" if active_role == "technician" else "PENDING"
        notifications: list[dict[str, Any]] = []
        for r in requests_list:
            if str(r.get("status", "")) != target_status:
                continue
            utility_name = str(r.get("utility", ""))
            is_3d = _is_3d_printer_utility(utility_name)
            item: dict[str, Any] = {
                "stage": target_status,
                "request_code": str(r.get("request_code", "")),
                "person_name": str(r.get("person_name", "")),
                "roll_number": str(r.get("roll_number", "")),
                "utility": utility_name,
                "start_time": str(r.get("start_time") or r.get("schedule_when") or ""),
                "purpose": str(r.get("purpose", "")),
                "created_at": str(r.get("created_at", "")),
                "is_3d_printer": is_3d,
            }
            if active_role == "advisor" and is_3d:
                item["filament_type"] = str(r.get("filament_type", "") or "")
                item["filament_weight"] = str(r.get("filament_weight", "") or "")
                item["estimated_print_time"] = str(r.get("estimated_print_time", "") or "")
            notifications.append(item)
        return notifications

    def get_dashboard_state(self, token: str | None = None) -> dict[str, Any]:
        session_user = self.get_session_user(token) if token else None
        active_role = session_user["role"] if session_user else self.role

        # Strictly scoped student view: only their own requests + equipment catalog + live booking status
        cur_dt = now_dt()
        if active_role == "student" and session_user:
            my_requests = self.list_requests(submitted_by=session_user["username"])
            return {
                "app_title": APP_TITLE,
                "version": APP_VERSION,
                "cloud_mode": self.cloud_mode,
                "server_time": cur_dt.strftime("%Y-%m-%d %H:%M:%S"),
                "server_epoch_ms": int(cur_dt.timestamp() * 1000),
                "station_name": self.station_name,
                "role": "student",
                "current_user": session_user,
                "equipment_list": self.list_equipment(),
                "start_time_options": list(START_TIME_OPTIONS),
                "utility_requests": my_requests,
                "pending_notifications": [],
                "counts": {
                    "total": len(my_requests),
                    "pending": sum(1 for r in my_requests if r["status"] in ("PENDING", "PENDING_TECH")),
                    "approved": sum(1 for r in my_requests if r["status"] == "APPROVED"),
                    "rejected": sum(1 for r in my_requests if r["status"] == "REJECTED"),
                },
            }

        requests_list = self.list_requests()
        approved_count = sum(1 for r in requests_list if r["status"] == "APPROVED")
        pending_count = sum(1 for r in requests_list if r["status"] == "PENDING")
        rejected_count = sum(1 for r in requests_list if r["status"] == "REJECTED")
        ips = detect_lan_ips()
        with self.lock:
            incoming = list(self.incoming_requests.values())
            outgoing = dict(self.outgoing_request) if self.outgoing_request else None
            last_scan = dict(self.last_network_scan) if self.last_network_scan else None

        state_payload: dict[str, Any] = {
            "app_title": APP_TITLE,
            "version": APP_VERSION,
            "cloud_mode": self.cloud_mode,
            "server_time": cur_dt.strftime("%Y-%m-%d %H:%M:%S"),
            "server_epoch_ms": int(cur_dt.timestamp() * 1000),
            "instance_id": self.instance_id,
            "connect_key": self.connect_key,
            "connect_key_formatted": format_connect_key(self.connect_key),
            "saved_advisor": self.get_saved_advisor() if active_role == "technician" else None,
            "station_name": self.station_name,
            "role": active_role,
            "current_user": session_user,
            "http_port": self.http_port,
            "lan_ips": ips,
            "primary_address": f"{ips[0]}:{self.http_port}",
            "public_tunnel": self.tunnel.status(),
            "equipment_list": self.list_equipment(),
            "start_time_options": list(START_TIME_OPTIONS),
            "active_bookings": self.list_active_bookings(),
            "discovered_peers": self.get_active_discovered_peers(),
            "last_network_scan": last_scan,
            "incoming_requests": incoming,
            "outgoing_request": outgoing,
            "connected_peer": self.public_peer_view(),
            "utility_requests": requests_list,
            "pending_notifications": self._build_pending_notifications(active_role, requests_list),
            "counts": {
                "total": len(requests_list),
                "pending": pending_count,
                "approved": approved_count,
                "rejected": rejected_count,
            },
            "csv_info": {
                "path": str(self.csv_path),
                "dir": str(self.csv_path.parent),
                "default_dir": str(self.default_csv_dir),
                "configured": (self._get_setting("csv_folder_confirmed") == "1"),
                "cloud_mode": bool(self.cloud_mode),
                "exists": self.csv_path.exists(),
                "approved_rows": approved_count,
                "approved_count": approved_count,
                "saved_count": approved_count + pending_count,
            },
            "storage_sync": self.get_sync_and_storage_status(),
        }
        if session_user and active_role in ("technician", "advisor"):
            state_payload["pending_password_resets"] = self.list_pending_password_resets()
            state_payload["deleted_student_emails"] = self._get_deleted_student_emails()
        if session_user and active_role == "technician":
            state_payload["registered_students"] = self.list_registered_students()
        return state_payload

    def set_csv_save_directory(self, folder_path: str) -> dict[str, Any]:
        raw = str(folder_path or "").strip()
        if not raw:
            raise ValueError("Please provide a valid folder path for saving the CSV file.")
        target_dir = Path(raw).expanduser().resolve()
        try:
            target_dir.mkdir(parents=True, exist_ok=True)
        except Exception as exc:
            raise ValueError(f"Could not create or access folder '{target_dir}': {exc}") from exc
        if not target_dir.is_dir():
            raise ValueError(f"'{target_dir}' is not a valid directory.")
        with self.csv_lock:
            self.csv_path = target_dir / "approved_utility_requests.csv"
        self._set_setting("csv_save_dir", str(target_dir))
        self._set_setting("csv_folder_confirmed", "1")
        if (target_dir / "equipment_bookings.json").exists():
            self.csv_manager.merge_equipment_bookings([], extra_read_path=target_dir / "equipment_bookings.json")
            self._recover_from_permanent_csvs()
        self.write_approved_csv()
        self.write_bookings_json()
        return {
            "csv_dir": str(target_dir),
            "csv_path": str(self.csv_path),
            "exists": self.csv_path.exists(),
        }

    def browse_csv_directory(self) -> str:
        if self.cloud_mode:
            return ""
        try:
            import tkinter as tk
            from tkinter import filedialog
            root = tk.Tk()
            root.withdraw()
            try:
                root.attributes("-topmost", True)
            except Exception:
                pass
            chosen = filedialog.askdirectory(
                title="Select Folder for Auto-Saving AIR Lab CSV",
                initialdir=str(self.csv_path.parent),
            )
            root.destroy()
            return str(Path(chosen).resolve()) if chosen else ""
        except Exception:
            return ""

    def start_background_workers(self) -> None:
        if self.cloud_mode:
            return
        threading.Thread(target=self._udp_listener_loop, daemon=True, name="udp-discovery-listen").start()
        threading.Thread(target=self._discovery_and_sync_loop, daemon=True, name="lan-beacon-sync").start()
        if self.sync_agent.remote_url and (self.sync_agent.auth_token or self.sync_agent.sync_secret):
            self.sync_agent.start()
        if self.auto_start_tunnel:
            def _boot_tunnel() -> None:
                st = self.tunnel.start(self.http_port)
                if st.get("active"):
                    self._publish_connect_key_record(force=True)
            threading.Thread(target=_boot_tunnel, daemon=True, name="auto-static-tunnel").start()

    def _udp_listener_loop(self) -> None:
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
        try:
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            sock.bind(("", self.discovery_port))
            sock.settimeout(1.5)
        except OSError:
            sock.close()
            return

        with sock:
            while not self.stop_event.is_set():
                try:
                    raw, addr = sock.recvfrom(4096)
                    info = json.loads(raw.decode("utf-8", errors="ignore"))
                    if isinstance(info, dict):
                        self.record_discovered_peer(info, source_ip=addr[0])
                except socket.timeout:
                    continue
                except Exception:
                    continue

    def _discovery_and_sync_loop(self) -> None:
        udp_sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
        try:
            udp_sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        except OSError:
            pass

        while not self.stop_event.is_set():
            beacon = json.dumps(self.public_hello()).encode("utf-8")
            targets = {"255.255.255.255"}
            for ip in detect_lan_ips():
                parts = ip.split(".")
                if len(parts) == 4 and not ip.startswith("127."):
                    targets.add(f"{parts[0]}.{parts[1]}.{parts[2]}.255")

            for bcast_ip in targets:
                try:
                    udp_sock.sendto(beacon, (bcast_ip, self.discovery_port))
                except OSError:
                    pass

            # Localhost multi-instance scan (enables testing Technician + Advisor on a single PC effortlessly)
            for candidate_port in PORT_SCAN_RANGE:
                if candidate_port == self.http_port:
                    continue
                try:
                    code, info = http_json_request(
                        "GET", f"http://127.0.0.1:{candidate_port}/api/peer/hello", timeout=0.35
                    )
                    if code == 200 and isinstance(info, dict):
                        self.record_discovered_peer(info, source_ip="127.0.0.1")
                except Exception:
                    pass

            self._publish_connect_key_record(force=False)
            self.sync_with_peer()
            self.stop_event.wait(3.0)

        udp_sock.close()


def make_handler(node: LabDashboardNode) -> type[BaseHTTPRequestHandler]:
    class DashboardHTTPHandler(BaseHTTPRequestHandler):
        server_version = "LabUtilityDashboard/1.0"

        def log_message(self, fmt: str, *args: Any) -> None:
            # Keep console output uncluttered
            return

        def _read_json(self) -> dict[str, Any]:
            length = int(self.headers.get("Content-Length", "0") or "0")
            if length <= 0:
                return {}
            raw = self.rfile.read(length).decode("utf-8", errors="replace")
            return json.loads(raw) if raw else {}

        def _send_json(self, status: int, data: dict[str, Any]) -> None:
            body = json.dumps(data).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def _send_csv_response(self, csv_bytes: bytes, filename: str | None = None) -> None:
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/csv; charset=utf-8")
            if filename:
                self.send_header("Content-Disposition", f'attachment; filename="{filename}"')
                self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(csv_bytes)))
            self.end_headers()
            self.wfile.write(csv_bytes)

        def _extract_auth_token(self, parsed_url: urllib.parse.SplitResult) -> str | None:
            header_tok = self.headers.get("X-Auth-Token")
            if header_tok:
                return header_tok.strip()
            auth_hdr = self.headers.get("Authorization", "")
            if auth_hdr.lower().startswith("bearer "):
                return auth_hdr[7:].strip()
            qs = urllib.parse.parse_qs(parsed_url.query)
            if "token" in qs and qs["token"]:
                return qs["token"][0].strip()
            return None

        def _require_user_auth(self, parsed_url: urllib.parse.SplitResult) -> str | None:
            tok = self._extract_auth_token(parsed_url)
            if not node.is_authenticated(tok):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"ok": False, "error": "Authentication required."})
                return None
            return tok

        def _require_staff_auth(self, parsed_url: urllib.parse.SplitResult) -> str | None:
            tok = self._require_user_auth(parsed_url)
            if not tok:
                return None
            user = node.get_session_user(tok)
            if not user or user.get("role") not in ("technician", "advisor"):
                self._send_json(HTTPStatus.FORBIDDEN, {"ok": False, "error": "Staff access required."})
                return None
            return tok

        def _require_technician_auth(self, parsed_url: urllib.parse.SplitResult) -> str | None:
            tok = self._require_user_auth(parsed_url)
            if not tok:
                return None
            user = node.get_session_user(tok)
            if not user or user.get("role") != "technician":
                self._send_json(HTTPStatus.FORBIDDEN, {"ok": False, "error": "Only the Lab Technician can perform this action."})
                return None
            return tok

        def _require_pair_auth(self) -> bool:
            pair_tok = self.headers.get("X-Pair-Token", "").strip()
            if not node.verify_pair_token(pair_tok):
                self._send_json(HTTPStatus.FORBIDDEN, {"ok": False, "error": "Invalid or inactive peer pairing token."})
                return False
            return True

        def _require_sync_auth(self, parsed_url: urllib.parse.SplitResult) -> bool:
            expected_secret = os.getenv("LAB_SYNC_SECRET", "").strip()
            provided_secret = self.headers.get("X-Sync-Token", "").strip()
            if expected_secret and provided_secret and secrets.compare_digest(provided_secret, expected_secret):
                return True
            return self._require_staff_auth(parsed_url) is not None

        def _bind_request_timezone(self, parsed_url: urllib.parse.SplitResult) -> None:
            tz_val = self.headers.get("X-Timezone-Offset")
            if not tz_val:
                qs = urllib.parse.parse_qs(parsed_url.query)
                if "tz_offset" in qs and qs["tz_offset"]:
                    tz_val = qs["tz_offset"][0]
            _REQ_TZ_LOCAL.offset_min = _parse_tz_offset_min(tz_val)

        def do_GET(self) -> None:
            parsed = urllib.parse.urlsplit(self.path)
            self._bind_request_timezone(parsed)
            try:
                self._handle_get(parsed)
            finally:
                _REQ_TZ_LOCAL.offset_min = None

        def _handle_get(self, parsed: urllib.parse.SplitResult) -> None:
            path = parsed.path

            if path in ("/", "/index.html", "/register"):
                if not node.index_html_path.exists():
                    self._send_json(HTTPStatus.INTERNAL_SERVER_ERROR, {"error": "index.html missing."})
                    return
                html_bytes = node.index_html_path.read_bytes()
                self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                self.send_header("Pragma", "no-cache")
                self.send_header("Content-Length", str(len(html_bytes)))
                self.end_headers()
                self.wfile.write(html_bytes)
                return

            if path == "/healthz":
                self._send_json(HTTPStatus.OK, {"ok": True, "cloud_mode": node.cloud_mode, "version": APP_VERSION})
                return

            if path == "/api/equipment":
                self._send_json(
                    HTTPStatus.OK,
                    {
                        "ok": True,
                        "equipment_list": node.list_equipment(),
                        "start_time_options": list(START_TIME_OPTIONS),
                    },
                )
                return

            if path == "/api/equipment/specs":
                self._send_json(
                    HTTPStatus.OK,
                    {
                        "ok": True,
                        "specs": node.list_equipment_specs(),
                    },
                )
                return

            if path.startswith("/api/equipment/image/"):
                raw_name = path[len("/api/equipment/image/") :]
                img_res = node.read_equipment_image(raw_name)
                if not img_res:
                    self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": "Equipment image not found."})
                    return
                img_bytes, mime_type = img_res
                self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", mime_type)
                self.send_header("Cache-Control", "public, max-age=300")
                self.send_header("Content-Length", str(len(img_bytes)))
                self.end_headers()
                self.wfile.write(img_bytes)
                return

            if path == "/api/peer/hello":
                self._send_json(HTTPStatus.OK, node.public_hello())
                return

            if path == "/api/peer/csv-export":
                if not self._require_pair_auth():
                    return
                self._send_csv_response(node.export_csv_bytes())
                return

            if path == "/api/peer/students-export":
                if not self._require_pair_auth():
                    return
                self._send_csv_response(node.build_students_csv_bytes())
                return

            if path == "/api/peer/requests-export":
                if not self._require_pair_auth():
                    return
                self._send_csv_response(node.build_all_requests_csv_bytes())
                return

            if path == "/api/state":
                tok = self._require_user_auth(parsed)
                if not tok:
                    return
                self._send_json(HTTPStatus.OK, {"ok": True, "state": node.get_dashboard_state(token=tok)})
                return

            if path == "/api/csv/export":
                if not self._require_staff_auth(parsed):
                    return
                filename = f"approved_utility_requests_{now_dt().strftime('%Y%m%d_%H%M%S')}.csv"
                self._send_csv_response(node.export_csv_bytes(), filename=filename)
                return

            if path == "/api/students/export":
                if not self._require_staff_auth(parsed):
                    return
                filename = f"registered_students_{now_dt().strftime('%Y%m%d_%H%M%S')}.csv"
                self._send_csv_response(node.export_students_csv_bytes(), filename=filename)
                return

            if path == "/api/requests/export":
                if not self._require_staff_auth(parsed):
                    return
                filename = f"all_utility_applications_{now_dt().strftime('%Y%m%d_%H%M%S')}.csv"
                self._send_csv_response(node.export_all_requests_csv_bytes(), filename=filename)
                return

            if path == "/api/bookings/export":
                if not self._require_staff_auth(parsed):
                    return
                self._send_json(
                    HTTPStatus.OK,
                    {"ok": True, "version": 1, "updated_at": now_str(), "bookings": node.list_all_bookings()},
                )
                return

            if path == "/api/sync/status":
                if not self._require_staff_auth(parsed):
                    return
                self._send_json(HTTPStatus.OK, {"ok": True, "storage_sync": node.get_sync_and_storage_status()})
                return

            if path == "/api/sync/pull":
                if not self._require_sync_auth(parsed):
                    return
                self._send_json(HTTPStatus.OK, node.build_sync_pull_payload())
                return

            if path == "/api/backups":
                if not self._require_staff_auth(parsed):
                    return
                self._send_json(HTTPStatus.OK, {"ok": True, "backups": node.csv_manager.list_backups()})
                return

            self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": "Not found."})

        def do_POST(self) -> None:
            parsed = urllib.parse.urlsplit(self.path)
            self._bind_request_timezone(parsed)
            try:
                self._handle_post(parsed)
            finally:
                _REQ_TZ_LOCAL.offset_min = None

        def _handle_post(self, parsed: urllib.parse.SplitResult) -> None:
            path = parsed.path

            try:
                body = self._read_json()
            except json.JSONDecodeError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": "Invalid JSON body."})
                return

            if path == "/api/sync/ack":
                if not self._require_sync_auth(parsed):
                    return
                res = node.acknowledge_sync(
                    request_codes=list(body.get("request_codes") or []),
                    student_emails=list(body.get("student_emails") or []),
                )
                self._send_json(HTTPStatus.OK, {"ok": True, **res})
                return

            if path == "/api/sync/push-recovery":
                if not self._require_sync_auth(parsed):
                    return
                res = node.push_recovery_from_csv_payload(
                    students=list(body.get("students") or []),
                    requests=list(body.get("requests") or []),
                    bookings=list(body.get("bookings") or []),
                )
                self._send_json(HTTPStatus.OK, {"ok": True, **res})
                return

            if path == "/api/sync/configure":
                if not self._require_technician_auth(parsed):
                    return
                host_mode = str(body.get("host_mode", "")).strip()
                remote_url = body.get("remote_url")
                if host_mode in ("primary", "secondary"):
                    node._set_setting("host_mode", host_mode)
                node.sync_agent.configure(
                    remote_url=str(remote_url) if remote_url is not None else None,
                    auth_token=tok,
                    host_mode=host_mode if host_mode in ("primary", "secondary") else None,
                )
                if body.get("sync_now"):
                    node.sync_agent.sync_once()
                self._send_json(HTTPStatus.OK, {"ok": True, "storage_sync": node.get_sync_and_storage_status(), "state": node.get_dashboard_state(token=tok)})
                return

            if path == "/api/sync/autostart":
                if not self._require_technician_auth(parsed):
                    return
                try:
                    enabled = bool(body.get("enabled", False))
                    actual = set_windows_autostart(enabled)
                    self._send_json(HTTPStatus.OK, {"ok": True, "autostart_enabled": actual, "state": node.get_dashboard_state(token=tok)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/backups/create":
                if not self._require_staff_auth(parsed):
                    return
                try:
                    manifest = node.csv_manager.create_backup(reason="manual")
                    self._send_json(HTTPStatus.OK, {"ok": True, "backup": manifest, "backups": node.csv_manager.list_backups(), "state": node.get_dashboard_state(token=tok)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/backups/restore":
                if not self._require_technician_auth(parsed):
                    return
                try:
                    res = node.csv_manager.restore_backup(
                        backup_id=str(body.get("backup_id", "")),
                        confirm=bool(body.get("confirm", False)),
                    )
                    rec_res = node._recover_from_permanent_csvs()
                    self._send_json(HTTPStatus.OK, {"ok": True, **res, **rec_res, "state": node.get_dashboard_state(token=tok)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            # Public Login & Student Registration Endpoints
            if path == "/api/login":
                username = str(body.get("username", ""))
                password = str(body.get("password", ""))
                token = node.login(username, password)
                if not token:
                    self._send_json(
                        HTTPStatus.UNAUTHORIZED,
                        {"ok": False, "error": "Invalid credentials. Use lowercase username and password."},
                    )
                    return
                self._send_json(HTTPStatus.OK, {"ok": True, "token": token, "state": node.get_dashboard_state(token=token)})
                return

            if path == "/api/register":
                try:
                    token, user_info = node.register_student(body)
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, "token": token, "user": user_info, "state": node.get_dashboard_state(token=token)},
                    )
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/auth/forgot-password/request-otp":
                try:
                    delivery_mode, message = node.request_password_reset_otp(str(body.get("email", "")))
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, "delivery_mode": delivery_mode, "message": message},
                    )
                except OtpServiceUnavailableError as exc:
                    self._send_json(HTTPStatus.SERVICE_UNAVAILABLE, {"ok": False, "error": str(exc)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/auth/forgot-password/verify-reset":
                try:
                    message = node.verify_password_reset_otp(
                        raw_email=str(body.get("email", "")),
                        raw_otp=str(body.get("otp", "")),
                        new_password=str(body.get("new_password", "")),
                        confirm_password=str(body.get("confirm_password", "")),
                    )
                    self._send_json(HTTPStatus.OK, {"ok": True, "message": message})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/auth/forgot-password/reset-by-pin":
                try:
                    message = node.reset_password_by_pin(
                        raw_email=str(body.get("email", "")),
                        raw_pin=str(body.get("recovery_pin", "")),
                        new_password=str(body.get("new_password", "")),
                        confirm_password=str(body.get("confirm_password", "")),
                    )
                    self._send_json(HTTPStatus.OK, {"ok": True, "message": message})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            # Peer-to-Peer Handshake Endpoints (LAN & Direct Key)
            if path == "/api/peer/connect-direct":
                try:
                    res = node.receive_peer_connect_direct(body, caller_ip=self.client_address[0])
                    self._send_json(HTTPStatus.OK, res)
                except PermissionError as exc:
                    self._send_json(HTTPStatus.FORBIDDEN, {"ok": False, "error": str(exc)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/peer/connect-request":
                try:
                    res = node.receive_peer_connect_request(body, caller_ip=self.client_address[0])
                    self._send_json(HTTPStatus.OK, res)
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/peer/connect-accept":
                try:
                    res = node.receive_peer_connect_accept(body, caller_ip=self.client_address[0])
                    self._send_json(HTTPStatus.OK, res)
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/peer/connect-decline":
                res = node.receive_peer_connect_decline(body)
                self._send_json(HTTPStatus.OK, res)
                return

            # Authenticated Peer-to-Peer Data Endpoints
            if path == "/api/peer/heartbeat":
                if not self._require_pair_auth():
                    return
                with node.lock:
                    if node.connected_peer:
                        node.connected_peer["online"] = True
                        node.connected_peer["last_seen"] = now_str()
                        if body.get("station_name"):
                            node.connected_peer["station_name"] = str(body["station_name"])
                        if body.get("role") in ("technician", "advisor"):
                            node.connected_peer["role"] = str(body["role"])
                self._send_json(
                    HTTPStatus.OK,
                    {"ok": True, "station_name": node.station_name, "role": node.role},
                )
                return

            if path == "/api/peer/disconnect":
                if not self._require_pair_auth():
                    return
                node.disconnect_peer(notify_remote=False)
                self._send_json(HTTPStatus.OK, {"ok": True})
                return

            if path == "/api/peer/utility-request":
                if not self._require_pair_auth():
                    return
                try:
                    node.receive_peer_utility_request(body.get("request") or {})
                    self._send_json(HTTPStatus.OK, {"ok": True})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/peer/clear-requests":
                if not self._require_pair_auth():
                    return
                res = node.clear_requests_and_csv(notify_peer=False)
                self._send_json(HTTPStatus.OK, {"ok": True, **res})
                return

            if path == "/api/peer/utility-decision":
                if not self._require_pair_auth():
                    return
                with node.lock:
                    peer_access = (
                        str(node.connected_peer.get("peer_access") or node.connected_peer.get("role", ""))
                        if node.connected_peer
                        else ""
                    )
                if node.role == "technician" and peer_access != "advisor":
                    self._send_json(
                        HTTPStatus.FORBIDDEN,
                        {
                            "ok": False,
                            "error": "This PC is connected as a regular User, not the saved Lab in Charge. Only the Lab Technician can set it as Lab in Charge.",
                        },
                    )
                    return
                try:
                    node.receive_peer_utility_decision(body.get("decision") or {})
                    self._send_json(HTTPStatus.OK, {"ok": True})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            # Authenticated Dashboard User Endpoints
            tok = self._require_user_auth(parsed)
            if not tok:
                return

            if path == "/api/logout":
                node.logout(tok)
                self._send_json(HTTPStatus.OK, {"ok": True})
                return

            if path == "/api/students/delete":
                if not self._require_technician_auth(parsed):
                    return
                try:
                    raw_emails = body.get("emails")
                    if not isinstance(raw_emails, list):
                        raw_emails = [body.get("email")] if body.get("email") else []
                    res = node.delete_registered_students([str(e) for e in raw_emails])
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, **res, "state": node.get_dashboard_state(token=tok)},
                    )
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/auth/reset-password":
                try:
                    res = node.reset_password(
                        token=tok,
                        current_password=str(body.get("current_password", "")),
                        new_password=str(body.get("new_password", "")),
                        confirm_password=str(body.get("confirm_password", "")),
                    )
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, "user": res, "state": node.get_dashboard_state(token=tok)},
                    )
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/requests/create":
                try:
                    rec = node.create_utility_request(body, session_token=tok)
                    self._send_json(HTTPStatus.OK, {"ok": True, "request": rec, "state": node.get_dashboard_state(token=tok)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            # Staff-only endpoints (Lab Technician / Lab in Charge)
            if not self._require_staff_auth(parsed):
                return

            if path == "/api/tunnel/start":
                st = node.tunnel.start(node.http_port)
                if st.get("active"):
                    threading.Thread(target=node._publish_connect_key_record, args=(True,), daemon=True).start()
                    self._send_json(HTTPStatus.OK, {"ok": True, "tunnel": st, "state": node.get_dashboard_state(token=tok)})
                else:
                    self._send_json(
                        HTTPStatus.BAD_REQUEST,
                        {"ok": False, "error": st.get("error") or "Failed to start public tunnel.", "tunnel": st, "state": node.get_dashboard_state(token=tok)},
                    )
                return

            if path == "/api/tunnel/stop":
                st = node.tunnel.stop()
                self._send_json(HTTPStatus.OK, {"ok": True, "tunnel": st, "state": node.get_dashboard_state(token=tok)})
                return

            if path == "/api/connect/by-key":
                try:
                    out = node.connect_by_key(str(body.get("connect_key", "")))
                    self._send_json(HTTPStatus.OK, {"ok": True, "outgoing": out, "state": node.get_dashboard_state(token=tok)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/advisor/set":
                if not self._require_technician_auth(parsed):
                    return
                try:
                    target_key = str(body.get("connect_key", "")).strip()
                    target_name = str(body.get("station_name", "")).strip()
                    target_peer_id = str(body.get("peer_id", "")).strip()
                    if not target_key and node.connected_peer:
                        target_key = str(node.connected_peer.get("connect_key", ""))
                        target_name = target_name or str(node.connected_peer.get("station_name", ""))
                        target_peer_id = target_peer_id or str(node.connected_peer.get("peer_id", ""))
                    saved = node.set_saved_advisor(target_key, target_name, target_peer_id)
                    self._send_json(HTTPStatus.OK, {"ok": True, "saved_advisor": saved, "state": node.get_dashboard_state(token=tok)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/advisor/clear":
                if not self._require_technician_auth(parsed):
                    return
                node.clear_saved_advisor()
                self._send_json(HTTPStatus.OK, {"ok": True, "state": node.get_dashboard_state(token=tok)})
                return

            if path == "/api/config":
                try:
                    updated = node.update_config(
                        role=body.get("role"),
                        station_name=body.get("station_name"),
                        session_token=tok,
                    )
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, "config": updated, "state": node.get_dashboard_state(token=tok)},
                    )
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/connect/send":
                try:
                    out = node.send_connection_request(str(body.get("address", "")))
                    self._send_json(HTTPStatus.OK, {"ok": True, "outgoing": out, "state": node.get_dashboard_state(token=tok)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/connect/respond":
                try:
                    res = node.respond_to_connection_request(
                        request_id=str(body.get("request_id", "")),
                        action=str(body.get("action", "")),
                    )
                    self._send_json(HTTPStatus.OK, {"ok": True, "result": res, "state": node.get_dashboard_state(token=tok)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/connect/disconnect":
                node.disconnect_peer(notify_remote=True)
                self._send_json(HTTPStatus.OK, {"ok": True, "state": node.get_dashboard_state(token=tok)})
                return

            if path == "/api/network/scan":
                try:
                    extra_ports = body.get("extra_ports") if isinstance(body.get("extra_ports"), list) else None
                    scan_res = node.scan_wifi_devices(extra_ports=extra_ports)
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, "scan": scan_res, "state": node.get_dashboard_state(token=tok)},
                    )
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/network/alias":
                try:
                    res = node.set_device_alias(
                        alias_key=str(body.get("alias_key", "")),
                        user_name=str(body.get("user_name", "")),
                    )
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, "alias": res, "state": node.get_dashboard_state(token=tok)},
                    )
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/slots/close":
                if not self._require_staff_auth(parsed):
                    return
                try:
                    closed = node.close_equipment_booking(str(body.get("booking_id", "")))
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, "booking": closed, "state": node.get_dashboard_state(token=tok)},
                    )
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/requests/tech-review":
                if not self._require_technician_auth(parsed):
                    return
                try:
                    rec = node.review_student_request_as_technician(
                        request_code=str(body.get("request_code", "")),
                        action=str(body.get("action", "")),
                        note=str(body.get("note", "")),
                        session_token=tok,
                        filament_type=str(body.get("filament_type", "")),
                        filament_weight=str(body.get("filament_weight", "")),
                        estimated_print_time=str(body.get("estimated_print_time", "")),
                        technician_note=str(body.get("technician_note") or body.get("note") or body.get("comment") or ""),
                    )
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, "request": rec, "state": node.get_dashboard_state(token=tok)},
                    )
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/requests/clear":
                res = node.clear_requests_and_csv(notify_peer=True)
                self._send_json(HTTPStatus.OK, {"ok": True, **res, "state": node.get_dashboard_state(token=tok)})
                return

            if path == "/api/csv/location":
                if not self._require_staff_auth(parsed):
                    return
                try:
                    info = node.set_csv_save_directory(str(body.get("csv_dir", "")))
                    self._send_json(
                        HTTPStatus.OK,
                        {"ok": True, **info, "state": node.get_dashboard_state(token=tok)},
                    )
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            if path == "/api/csv/browse":
                if not self._require_staff_auth(parsed):
                    return
                chosen = node.browse_csv_directory()
                self._send_json(HTTPStatus.OK, {"ok": True, "csv_dir": chosen})
                return

            if path == "/api/requests/decide":
                try:
                    rec = node.decide_utility_request(
                        request_code=str(body.get("request_code", "")),
                        decision=str(body.get("decision", "")),
                        advisor_note=str(body.get("advisor_note", "")),
                        session_token=tok,
                    )
                    self._send_json(HTTPStatus.OK, {"ok": True, "request": rec, "state": node.get_dashboard_state(token=tok)})
                except Exception as exc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"ok": False, "error": str(exc)})
                return

            self._send_json(HTTPStatus.NOT_FOUND, {"ok": False, "error": "Unknown endpoint."})

    return DashboardHTTPHandler


def bind_http_server(host: str, requested_port: int, node_factory: Any) -> tuple[ThreadingHTTPServer, LabDashboardNode]:
    candidates = [requested_port] if requested_port > 0 else list(range(DEFAULT_HTTP_PORT, DEFAULT_HTTP_PORT + 20))
    last_err: Exception | None = None
    for port in candidates:
        try:
            # Create socket test / server bind
            temp_server = ThreadingHTTPServer((host, port), BaseHTTPRequestHandler)
            actual_port = temp_server.server_address[1]
            temp_server.server_close()

            node = node_factory(actual_port)
            httpd = ThreadingHTTPServer((host, actual_port), make_handler(node))
            return httpd, node
        except OSError as exc:
            last_err = exc
            continue
    raise RuntimeError(f"Unable to bind HTTP server port: {last_err}")


def _launch_desktop_app_window(url: str) -> None:
    """Open URL in an isolated Chrome/Edge desktop app window (no address bar or personal-profile popups)."""
    if os.name == "nt":
        local_appdata = Path(os.getenv("LOCALAPPDATA") or (Path.home() / "AppData" / "Local"))
        profile_dir = local_appdata / "AIRLabDashboard" / "BrowserProfile"
        try:
            profile_dir.mkdir(parents=True, exist_ok=True)
        except Exception:
            pass

        browser_candidates = [
            Path(r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe"),
            Path(r"C:\Program Files\Microsoft\Edge\Application\msedge.exe"),
            Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe"),
            Path(r"C:\Program Files (x86)\Google\Chrome\Application\chrome.exe"),
            local_appdata / "Google" / "Chrome" / "Application" / "chrome.exe",
        ]
        for exe in browser_candidates:
            if exe.exists():
                cmd = [
                    str(exe),
                    f"--app={url}",
                    "--no-first-run",
                    "--no-default-browser-check",
                    f"--user-data-dir={profile_dir}",
                ]
                if exe.name.lower() == "msedge.exe":
                    cmd.append("--disable-features=msEdgeAccountConsistency")
                try:
                    subprocess.Popen(
                        cmd,
                        creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0x08000000),
                    )
                    return
                except Exception:
                    pass
    webbrowser.open(url)


def _is_cloud_portal_reachable(url: str, timeout: float = 3.0) -> bool:
    try:
        parsed = urllib.parse.urlsplit(url)
        host = parsed.hostname
        port = parsed.port or (443 if parsed.scheme == "https" else 80)
        if not host:
            return False
        with socket.create_connection((host, port), timeout=timeout):
            return True
    except OSError:
        return False


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=APP_TITLE)
    parser.add_argument("--host", default="0.0.0.0", help="Bind address (default: 0.0.0.0)")
    parser.add_argument("--port", type=int, default=0, help="HTTP port (0 = auto-select starting at 8765)")
    parser.add_argument("--discovery-port", type=int, default=DEFAULT_DISCOVERY_PORT, help="UDP LAN discovery port")
    parser.add_argument("--data-dir", default=None, help="Custom directory for SQLite DB and CSV storage")
    parser.add_argument("--role", choices=["technician", "advisor"], default=None, help="Initial node role")
    parser.add_argument("--station-name", default=None, help="Initial PC station display name")
    parser.add_argument("--equipment-dir", default=None, help="Directory containing equipment photo files")
    parser.add_argument("--cloud", action="store_true", help="Run in 24/7 Cloud Mode (shared multi-user DB, no LAN/tunnel)")
    parser.add_argument("--local", action="store_true", help="Force local offline server mode instead of 24/7 cloud portal")
    parser.add_argument("--no-tunnel", action="store_true", help="Do not auto-start static public student tunnel on startup")
    parser.add_argument("--no-browser", action="store_true", help="Do not auto-open web browser on startup")
    parser.add_argument("--sync-agent", action="store_true", help="Run headless Local CSV Synchronisation Agent in background")
    args = parser.parse_args(argv)

    env_cloud = (
        args.cloud
        or os.getenv("LAB_DASH_CLOUD", "").strip() == "1"
        or os.getenv("RENDER", "").strip().lower() == "true"
        or bool(os.getenv("RAILWAY_ENVIRONMENT"))
        or bool(os.getenv("FLY_APP_NAME"))
    )

    if args.sync_agent and not env_cloud:
        _, _, perm_data_dir = resolve_paths(args.data_dir, cloud_mode=False)
        csv_mgr = CsvDataManager(
            data_dir=perm_data_dir,
            backup_dir=(perm_data_dir.parent / "Backups") if perm_data_dir.name.lower() == "data" else (perm_data_dir / "Backups"),
        )
        agent = LocalCsvSyncAgent(
            csv_manager=csv_mgr,
            remote_url=os.getenv("LAB_DASH_CLOUD_URL", CLOUD_PORTAL_URL),
            sync_secret=os.getenv("LAB_SYNC_SECRET", ""),
            host_mode="primary",
        )
        agent.start()
        try:
            while True:
                time.sleep(5.0)
        except KeyboardInterrupt:
            agent.stop()
        return 0

    explicit_local_server = (
        args.local
        or args.port != 0
        or args.data_dir is not None
        or args.role is not None
        or args.no_browser
        or args.no_tunnel
    )
    launch_cloud_window_url = ""
    if not env_cloud and not explicit_local_server:
        cloud_url = os.getenv("LAB_DASH_CLOUD_URL", CLOUD_PORTAL_URL).strip()
        if cloud_url and _is_cloud_portal_reachable(cloud_url, timeout=3.5):
            perm_data_dir = default_permanent_base_dir() / "Data"
            sep = "&" if "?" in cloud_url else "?"
            launch_cloud_window_url = f"{cloud_url}{sep}exe_dir={urllib.parse.quote(str(perm_data_dir))}"
    effective_port = args.port
    if effective_port == 0 and os.getenv("PORT", "").isdigit():
        effective_port = int(os.environ["PORT"])

    exe_dir, asset_dir, data_dir = resolve_paths(args.data_dir, cloud_mode=env_cloud)
    default_csv_path = data_dir / "approved_utility_requests.csv"

    httpd, node = bind_http_server(
        args.host,
        effective_port,
        lambda port: LabDashboardNode(
            asset_dir=asset_dir,
            data_dir=data_dir,
            http_port=port,
            discovery_port=args.discovery_port,
            initial_role=args.role,
            initial_station_name=args.station_name,
            equipment_dir=args.equipment_dir,
            auto_start_tunnel=(not args.no_tunnel) and (not env_cloud),
            cloud_mode=env_cloud,
            csv_path=default_csv_path,
        ),
    )

    node.start_background_workers()
    local_url = f"http://127.0.0.1:{node.http_port}"
    lan_ips = detect_lan_ips()

    banner = [
        "=" * 68,
        f"  {APP_TITLE} v{APP_VERSION}",
        "=" * 68,
        f"  Station Name   : {node.station_name}",
        f"  Current Role   : {'Lab Technician' if node.role == 'technician' else 'Lab in Charge'}",
        f"  Local URL      : {local_url}",
        f"  Wi-Fi LAN IP   : {', '.join(f'{ip}:{node.http_port}' for ip in lan_ips)}",
        f"  Approved CSV   : {node.csv_path}",
        "  Login (Tech)   : admin / admin123",
        "  Login (Advisor): advisor / advisor123",
        "-" * 68,
        "  Keep this window open while using the dashboard. Press Ctrl+C to quit.",
        "=" * 68,
    ]
    if sys.stdout is not None:
        print("\n".join(banner), flush=True)

    if launch_cloud_window_url:
        _launch_desktop_app_window(launch_cloud_window_url)
    elif not args.no_browser and not env_cloud:
        threading.Timer(0.6, lambda: webbrowser.open(local_url)).start()

    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        if sys.stdout is not None:
            print("\nShutting down Lab Utility Dashboard...", flush=True)
    finally:
        node.stop_event.set()
        node.tunnel.stop()
        httpd.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
