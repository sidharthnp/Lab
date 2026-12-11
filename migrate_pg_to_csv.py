"""Safe PostgreSQL -> Permanent Local CSV Migration & Verification Utility.

Connects to `DATABASE_URL` (read-only), extracts the SQLite snapshot stored in
`airlab_db_snapshots`, exports all student registrations and approved/pending
utility requests, merges them non-destructively into the permanent local CSVs
via `CsvDataManager`, and verifies record counts and key integrity.
"""

from __future__ import annotations

import argparse
import os
import sqlite3
import ssl
import tempfile
import urllib.parse
from pathlib import Path
from typing import Any

from csv_data_manager import (
    APPROVED_CSV_COLUMNS,
    STUDENT_CSV_COLUMNS,
    CsvDataManager,
)


def _connect_pg(database_url: str):
    import pg8000.dbapi as pg8000_dbapi

    parsed = urllib.parse.urlsplit(database_url.strip())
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
            timeout=15,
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
                timeout=15,
            )
        raise


def migrate_pg_to_csv(database_url: str, csv_manager: CsvDataManager | None = None) -> dict[str, Any]:
    if not database_url or not database_url.strip():
        raise ValueError("DATABASE_URL is required for PostgreSQL migration.")

    mgr = csv_manager or CsvDataManager()
    pg_conn = _connect_pg(database_url)
    tmp_db_path: Path | None = None
    try:
        cur = pg_conn.cursor()
        cur.execute("SELECT db_bytes, updated_at FROM airlab_db_snapshots WHERE id = 1")
        row = cur.fetchone()
        if not row or not row[0]:
            return {
                "ok": True,
                "snapshot_found": False,
                "migrated_students": 0,
                "migrated_requests": 0,
                "total_csv_students": len(mgr.read_registered_students()),
                "total_csv_requests": len(mgr.read_approved_requests()),
            }

        raw_bytes = bytes(row[0])
        snapshot_updated_at = str(row[1] or "")
        with tempfile.NamedTemporaryFile(prefix="pg_migrate_", suffix=".db", delete=False) as tf:
            tmp_db_path = Path(tf.name)
        tmp_db_path.write_bytes(raw_bytes)

        sconn = sqlite3.connect(str(tmp_db_path))
        sconn.row_factory = sqlite3.Row
        try:
            stu_rows = sconn.execute(
                "SELECT * FROM users WHERE role = 'student' ORDER BY created_at DESC"
            ).fetchall()
            req_rows = sconn.execute(
                "SELECT * FROM utility_requests ORDER BY created_at ASC, decided_at ASC"
            ).fetchall()
        finally:
            sconn.close()

        reqs_by_email: dict[str, list[dict[str, Any]]] = {}
        for r in req_rows:
            sub = str(r["submitted_by"] or "").strip().lower()
            if sub:
                reqs_by_email.setdefault(sub, []).append(dict(r))

        student_dicts: list[dict[str, str]] = []
        for s in stu_rows:
            email_key = str(s["username"] or "").strip().lower()
            s_reqs = reqs_by_email.get(email_key, [])
            student_dicts.append(
                {
                    "Full Name": str(s["full_name"] or ""),
                    "Amrita Email": str(s["username"] or ""),
                    "Roll Number": str(s["roll_number"] or ""),
                    "Mobile Number": str(s["mobile_number"] or ""),
                    "Registered Date": str(s["created_at"] or s["updated_at"] or ""),
                    "Account Status": str(s["account_status"] or "Active"),
                    "Recovery PIN Configured": "Yes" if str(s["recovery_pin_hash"] or "").strip() else "No",
                    "Total Applications": str(len(s_reqs)),
                    "Approved": str(sum(1 for r in s_reqs if r.get("status") == "APPROVED")),
                    "Pending": str(sum(1 for r in s_reqs if r.get("status") in ("PENDING_TECH", "PENDING"))),
                    "Rejected": str(sum(1 for r in s_reqs if r.get("status") == "REJECTED")),
                    "Applied Utilities": ", ".join(dict.fromkeys(str(r.get("utility", "") or "").strip() for r in s_reqs if str(r.get("utility", "") or "").strip())),
                    "Latest Request ID": str(s_reqs[0].get("request_code", "") or "") if s_reqs else "",
                }
            )

        approved_dicts: list[dict[str, str]] = []
        for r in req_rows:
            if str(r["status"] or "") not in ("PENDING", "APPROVED"):
                continue
            approved_dicts.append(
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
                    "in_time": str(r["in_time"] or ""),
                    "purpose": str(r["purpose"] or ""),
                    "utility": str(r["utility"] or ""),
                    "start_time": str(r["start_time"] or ""),
                    "schedule_when": str(r["schedule_when"] or ""),
                    "remarks": str(r["remarks"] or ""),
                    "technician_note": str(r["technician_note"] or ""),
                    "filament_type": str(r["filament_type"] or ""),
                    "filament_weight": str(r["filament_weight"] or ""),
                    "estimated_print_time": str(r["estimated_print_time"] or ""),
                    "technician_station": str(r["technician_station"] or ""),
                    "advisor_station": str(r["advisor_station"] or ""),
                    "advisor_note": str(r["advisor_note"] or ""),
                }
            )

        mgr.create_backup(reason="pre_pg_migration")
        merged_students = mgr.merge_registered_students(student_dicts)
        merged_requests = mgr.merge_approved_requests(approved_dicts)

        # Verify every migrated key exists in the authoritative CSV
        csv_stu_keys = {r["Amrita Email"].strip().lower() for r in merged_students}
        csv_req_keys = {r["request_code"].strip() for r in merged_requests}
        assert all(s["Amrita Email"].strip().lower() in csv_stu_keys for s in student_dicts), "Student migration verification failed!"
        assert all(r["request_code"].strip() in csv_req_keys for r in approved_dicts), "Request migration verification failed!"

        return {
            "ok": True,
            "snapshot_found": True,
            "snapshot_updated_at": snapshot_updated_at,
            "migrated_students": len(student_dicts),
            "migrated_requests": len(approved_dicts),
            "total_csv_students": len(merged_students),
            "total_csv_requests": len(merged_requests),
            "data_dir": str(mgr.data_dir),
        }
    finally:
        pg_conn.close()
        if tmp_db_path is not None:
            tmp_db_path.unlink(missing_ok=True)


def main() -> int:
    parser = argparse.ArgumentParser(description="Migrate PostgreSQL snapshot records into permanent local CSV files.")
    parser.add_argument("--database-url", default=os.getenv("DATABASE_URL", ""), help="PostgreSQL DATABASE_URL")
    parser.add_argument("--data-dir", default=None, help="Target CSV data directory (defaults to %LOCALAPPDATA%\\AmritaLabUtility\\Data)")
    args = parser.parse_args()

    mgr = CsvDataManager(data_dir=Path(args.data_dir) if args.data_dir else None)
    result = migrate_pg_to_csv(args.database_url, csv_manager=mgr)
    print(result)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
