import os
import re
import time
import json
import secrets
import uuid
import math
import csv
import io
import calendar
import hashlib
import base64
import sqlite3
import shutil
import threading
from functools import wraps
import urllib.request
import urllib.error
from datetime import datetime, timedelta, timezone

IST = timezone(timedelta(hours=5, minutes=30))


def now_ist():
    return datetime.now(IST)
try:
    import requests as _requests
    _TG_SESSION = _requests.Session()
except Exception:
    _requests = None
    _TG_SESSION = None
from flask import Flask, request, jsonify, send_from_directory, Response, session
from werkzeug.security import generate_password_hash, check_password_hash

app = Flask(__name__)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.environ.get("DB_PATH", os.path.join(BASE_DIR, "triveni_ppc.db"))
BACKUP_DIR = os.path.join(BASE_DIR, "backups")
UPLOADS_COMPLAINTS_DIR = os.path.join(BASE_DIR, "uploads", "complaints")
UPLOADS_QC_DIR = os.path.join(BASE_DIR, "uploads", "qc")
MAX_COMPLAINT_PHOTO_BYTES = 750 * 1024  # 750 KB cap for client-compressed JPEG
SECRET_FILE = os.path.join(BASE_DIR, ".secret_key")
ALLOWED_PATHS = {"ppc/state", "ppc_v8/state", "ppc_v7/state", "ppc_v6/state", "allshops/state"}
MAX_BACKUPS = 14
OTP_TTL_SECONDS = 600  # 10 minutes
GEMINI_API_BASE = "https://generativelanguage.googleapis.com/v1beta/models"
GEMINI_CHAT_MODELS = ["gemini-2.5-flash", "gemini-2.5-flash-lite"]
GEMINI_STT_MODELS = ["gemini-2.5-flash", "gemini-2.5-flash-lite"]
AI_MAX_AUDIO_BYTES = 2 * 1024 * 1024  # 2 MB cap (~10s mobile clip is ~50-200 KB)
AI_RATE_LIMIT_PER_MIN = 12  # per-user guard for free-tier RPM
AI_VALID_TABS = {
    "home", "mc", "fab", "nc", "fit", "lots", "stock", "targets", "reports", "members", "admin",
    "complaints", "attendance", "leaves", "wip", "backup", "qc", "downtime", "handover", "notices"
}
AI_TAB_MODULE_MAP = {
    "complaints": "plant_complaints",
    "attendance": "staff_attendance",
    "leaves": "staff_leave",
    "wip": "wip_stage_handover",
    "backup": "staff_backup_coverage",
    "qc": "qc_rework",
    "downtime": "machine_downtime",
    "handover": "shift_handover",
    "notices": "plant_notice_board",
}
_ai_rate_lock = threading.Lock()
_ai_user_reqs = {}
_ai_feedback_lock = threading.Lock()
_tg_notify_lock = threading.Lock()
_tg_notify_reqs = {}
_app_update_lock = threading.Lock()
_last_tg_auto_attempt = 0.0

APP_VERSION = "2026.12.29-p6"
APP_UPDATE_TITLE = "Maintenance Department + Strict Complaints & Leave Role Filtering"
APP_UPDATE_NOTES = (
    "• Added official Maintenance department across Registration, Profile, Admin Member Management, Complaints, Attendance, Leave, Notice Board, and Shift Handover.\n"
    "• Restricted Complaints 'Assign To' dropdown and backend validation strictly to active Maintenance department staff.\n"
    "• Restricted Leave Approval Queue, Approve/Reject routes (HTTP 403 guard), and approver alerts strictly to Admin and Manager roles."
)

NOTICE_CATEGORIES = ("Factory Circular", "Overtime Instruction", "Safety Alert", "Holiday Notice", "General")
HANDOVER_SHIFTS = ("Shift A", "Shift B", "General")

WIP_STAGES = ("Fabrication", "Pre-Treatment", "Powder Coating", "Assembly", "Packing")
BACKUP_SHOPS = (
    "Machine Shop",
    "Fabrication",
    "Pre-Treatment",
    "Powder Coating",
    "Assembly / Fitting",
    "Body Conveyor Line",
    "Door Fitting Line",
    "Locker Making Line",
    "Maintenance",
    "Spare Shop",
    "Packing",
)
QC_DEFECT_TYPES = ("Paint Flaw", "Dent", "Welding/Alignment", "Missing Hardware", "Other")
QC_STATUSES = ("Pending Rework", "Reworked", "Cleared")
DOWNTIME_LINKED_CATEGORIES = ("Machine Breakdown", "Welding/Press Fault")

LEAVE_TYPES = ("Casual", "Sick", "Emergency", "Half-Day")
LEAVE_STATUSES = ("Pending", "Approved", "Rejected")

ATTENDANCE_STATUSES = ("Present", "Absent", "Late", "Half-Day", "On Leave")
SHOP_DEPT_LABELS = {
    "mc": "Machine Shop",
    "fab": "Fabrication",
    "nc": "Powder Coating",
    "fit": "Fitting Shop",
    "maint": "Maintenance",
    "all": "Plant Management",
}
STAFF_DEPARTMENTS = (
    "Machine Shop",
    "Fabrication",
    "Powder Coating",
    "Pre-Treatment",
    "Fitting Shop",
    "Maintenance",
    "Spare Shop",
    "Body Conveyor Line",
    "Door Fitting Line",
    "Locker Making Line",
    "Quality / QC",
    "Plant Management",
)

COMPLAINT_CATEGORIES = (
    "Machine Breakdown",
    "Electrical",
    "Welding/Press Fault",
    "Plumbing/Facility",
    "Safety/5S",
    "Line Tooling",
)
COMPLAINT_PRIORITIES = ("Normal", "Urgent", "Line-Stoppage")
COMPLAINT_STATUSES = ("Open", "In-Progress", "Closed")

DEFAULT_PLANT_MODULES = [
    ("wip_stage_handover",     "WIP Stage Handover",            "Track in-plant WIP handovers between production stages",            {}),
    ("plant_complaints",       "Plant Complaints & Photo Log",  "Log inside-plant complaints with photos and resolution tracking",   {"requireMandatoryPhotos": True, "maxPhotos": 3, "maxSizeKb": 500}),
    ("staff_attendance",       "Staff GPS Attendance",          "GPS check-in/out attendance for plant staff with admin overrides",    {"plantLat": 0, "plantLng": 0, "geofenceMeters": 150, "cutoffTimeIst": "10:30", "enforceGeofence": True}),
    ("staff_leave",            "Staff Leave Approval",          "Staff leave requests and Manager/Admin approval workflow",          {"requireReason": True}),
    ("staff_backup_coverage",  "Staff Backup Coverage",         "Assign backup staff coverage when a team member is on leave",       {}),
    ("qc_rework",              "QC Inspection & Rework",        "In-process quality inspection logs and rework tracking",            {}),
    ("machine_downtime",       "Machine Downtime Log",          "Log power press, welding, and booth breakdowns and repair times",   {}),
    ("shift_handover",         "Shift Handover Notes",          "Shift A to Shift B supervisor handover logs and pending items",     {}),
    ("plant_notice_board",     "Plant Notice Board",            "Pinned inside-plant circulars and operational notices for staff",   {}),
    ("telegram_module_alerts", "Telegram Module Alerts",        "Send automated Telegram alerts for enabled plant modules",          {"notifyComplaints": True, "notifyLeave": True, "notifyDowntime": True}),
    ("ai_assistant",           "AI Voice Assistant (Vani)",     "Bilingual Hindi/English inside-plant voice & chat assistant for staff", {}),
]
PLANT_MODULE_META = {k: {"label": lbl, "description": desc, "defaultConfig": cfg} for k, lbl, desc, cfg in DEFAULT_PLANT_MODULES}


def _get_deploy_id():
    h = hashlib.sha256()
    for fname in ("server.py", "index.html", "sw.js", "manifest.json"):
        fpath = os.path.join(BASE_DIR, fname)
        if os.path.exists(fpath):
            try:
                with open(fpath, "rb") as fh:
                    h.update(fh.read())
            except Exception:
                pass
    return f"{APP_VERSION}:{h.hexdigest()[:8]}"

_last_backup_date = None


def _load_secret_key():
    env_key = os.environ.get("SECRET_KEY", "").strip()
    if env_key:
        return env_key
    try:
        if os.path.exists(SECRET_FILE):
            with open(SECRET_FILE, "r", encoding="utf-8") as f:
                k = f.read().strip()
                if k:
                    return k
        k = secrets.token_hex(32)
        with open(SECRET_FILE, "w", encoding="utf-8") as f:
            f.write(k)
        return k
    except Exception:
        return "triveni-ppc-fallback-secret-key-change-me"


app.secret_key = _load_secret_key()
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(days=30)

DEFAULT_USERS = [
    {"id": "u_admin", "loginId": "admin",    "name": "System Admin",   "pin": "0000", "role": "admin",      "shop": "all", "shift": "AB", "responsibility": "Full Control, Modify & Delete",   "blocked": False, "pending": False},
    {"id": "u_mgr",   "loginId": "manager",  "name": "Plant Manager",  "pin": "9999", "role": "manager",    "shop": "all", "shift": "AB", "responsibility": "Targets, Members & Verification", "blocked": False, "pending": False},
    {"id": "u_inc",   "loginId": "incharge", "name": "Plant Incharge", "pin": "8888", "role": "incharge",   "shop": "all", "shift": "AB", "responsibility": "Daily Shop Submissions",          "blocked": False, "pending": False},
    {"id": "u_sup1",  "loginId": "sup1",     "name": "Manoj Sharma",   "pin": "1001", "role": "supervisor", "shop": "mc",  "shift": "A",  "responsibility": "Machine Shop Flow View",          "blocked": False, "pending": False},
    {"id": "u_sup2",  "loginId": "sup2",     "name": "Pardeep Verma",  "pin": "1002", "role": "supervisor", "shop": "fab", "shift": "A",  "responsibility": "Fabrication Flow View",           "blocked": False, "pending": False},
    {"id": "u_sup3",  "loginId": "sup3",     "name": "Rahul Singh",    "pin": "1003", "role": "supervisor", "shop": "nc",  "shift": "B",  "responsibility": "Powder Coating Flow View",        "blocked": False, "pending": False},
    {"id": "u_sup4",  "loginId": "sup4",     "name": "Sandeep Kumar",  "pin": "1004", "role": "supervisor", "shop": "fit", "shift": "B",  "responsibility": "Fitting Flow View",               "blocked": False, "pending": False},
]

DEFAULT_ROLES = [
    {"key": "admin",      "name": "Admin",          "level": 1, "system": True, "perms": {"submitReports": True,  "registerLots": True,  "verifyReports": True,  "assignTargets": True,  "viewMembers": True,  "approveMembers": True,  "modifyMembers": True,  "modifyDelete": True,  "viewReports": True}},
    {"key": "manager",    "name": "Manager",        "level": 2, "system": True, "perms": {"submitReports": False, "registerLots": True,  "verifyReports": True,  "assignTargets": True,  "viewMembers": True,  "approveMembers": True,  "modifyMembers": False, "modifyDelete": False, "viewReports": True}},
    {"key": "incharge",   "name": "Plant Incharge", "level": 3, "system": True, "perms": {"submitReports": True,  "registerLots": True,  "verifyReports": False, "assignTargets": False, "viewMembers": False, "approveMembers": False, "modifyMembers": False, "modifyDelete": False, "viewReports": True}},
    {"key": "supervisor", "name": "Supervisor",     "level": 4, "system": True, "perms": {"submitReports": True,  "registerLots": False, "verifyReports": False, "assignTargets": False, "viewMembers": False, "approveMembers": False, "modifyMembers": False, "modifyDelete": False, "viewReports": True}},
]


def get_conn():
    return sqlite3.connect(DB_PATH, timeout=15)


def init_db():
    os.makedirs(BACKUP_DIR, exist_ok=True)
    os.makedirs(UPLOADS_COMPLAINTS_DIR, exist_ok=True)
    os.makedirs(UPLOADS_QC_DIR, exist_ok=True)
    with get_conn() as conn:
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("PRAGMA synchronous=NORMAL;")
        conn.execute("""
            CREATE TABLE IF NOT EXISTS docs (
                path TEXT PRIMARY KEY,
                data TEXT NOT NULL,
                version INTEGER NOT NULL,
                updated_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS otps (
                login_id TEXT PRIMARY KEY,
                name TEXT NOT NULL,
                mobile TEXT NOT NULL,
                code TEXT NOT NULL,
                expires_at INTEGER NOT NULL,
                created_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS tg_links (
                login_id TEXT PRIMARY KEY,
                chat_id TEXT NOT NULL,
                updated_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS reg_otps (
                login_id TEXT PRIMARY KEY,
                mobile TEXT NOT NULL,
                code TEXT NOT NULL,
                verified INTEGER NOT NULL DEFAULT 0,
                expires_at INTEGER NOT NULL,
                created_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS ai_feedback (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                query TEXT NOT NULL,
                reply_source TEXT NOT NULL,
                rating TEXT NOT NULL,
                lang TEXT NOT NULL,
                role TEXT NOT NULL,
                created_at TEXT NOT NULL
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS module_settings (
                module_key TEXT PRIMARY KEY,
                is_enabled INTEGER NOT NULL DEFAULT 1,
                config_json TEXT NOT NULL DEFAULT '{}',
                updated_by TEXT NOT NULL DEFAULT 'System',
                updated_at_ist TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS module_audit_log (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                module_key TEXT NOT NULL,
                new_state TEXT NOT NULL,
                admin_name TEXT NOT NULL,
                timestamp_ist TEXT NOT NULL
            )
        """)
        seed_ts = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p IST")
        conn.execute("""
            CREATE TABLE IF NOT EXISTS plant_complaints (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                category TEXT NOT NULL,
                department TEXT NOT NULL,
                machine_or_station TEXT NOT NULL,
                priority TEXT NOT NULL DEFAULT 'Normal',
                description TEXT NOT NULL,
                before_photo TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Open',
                assigned_to TEXT NOT NULL DEFAULT '',
                raised_by TEXT NOT NULL,
                created_at_ist TEXT NOT NULL,
                after_photo TEXT NOT NULL DEFAULT '',
                resolution_remarks TEXT NOT NULL DEFAULT '',
                closed_by TEXT NOT NULL DEFAULT '',
                closed_at_ist TEXT NOT NULL DEFAULT '',
                created_ts INTEGER NOT NULL DEFAULT 0,
                created_date TEXT NOT NULL DEFAULT ''
            )
        """)
        for m_key, _m_lbl, _m_desc, m_cfg in DEFAULT_PLANT_MODULES:
            conn.execute(
                """
                INSERT OR IGNORE INTO module_settings
                    (module_key, is_enabled, config_json, updated_by, updated_at_ist)
                VALUES (?, 1, ?, 'System', ?)
                """,
                (m_key, json.dumps(m_cfg, separators=(",", ":")), seed_ts),
            )
        # Ensure existing Section 2 plant_complaints config gets default requireMandatoryPhotos=True if absent
        pc_row = conn.execute(
            "SELECT config_json FROM module_settings WHERE module_key = 'plant_complaints'"
        ).fetchone()
        if pc_row:
            try:
                pc_cfg = json.loads(pc_row[0] or "{}")
                if not isinstance(pc_cfg, dict):
                    pc_cfg = {}
            except Exception:
                pc_cfg = {}
            if "requireMandatoryPhotos" not in pc_cfg:
                pc_cfg["requireMandatoryPhotos"] = True
                conn.execute(
                    "UPDATE module_settings SET config_json = ? WHERE module_key = 'plant_complaints'",
                    (json.dumps(pc_cfg, separators=(",", ":")),),
                )
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_attendance (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id TEXT NOT NULL,
                login_id TEXT NOT NULL,
                staff_name TEXT NOT NULL,
                role TEXT NOT NULL DEFAULT '',
                department TEXT NOT NULL DEFAULT 'Plant Management',
                work_date TEXT NOT NULL,
                status TEXT NOT NULL DEFAULT 'Present',
                check_in_ist TEXT NOT NULL DEFAULT '',
                check_in_lat REAL,
                check_in_lng REAL,
                check_in_distance_m REAL,
                check_out_ist TEXT NOT NULL DEFAULT '',
                check_out_lat REAL,
                check_out_lng REAL,
                check_out_distance_m REAL,
                is_override INTEGER NOT NULL DEFAULT 0,
                override_remark TEXT NOT NULL DEFAULT '',
                override_by TEXT NOT NULL DEFAULT '',
                override_at_ist TEXT NOT NULL DEFAULT '',
                updated_at_ist TEXT NOT NULL DEFAULT '',
                UNIQUE(user_id, work_date)
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_attendance_audit (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id TEXT NOT NULL,
                staff_name TEXT NOT NULL,
                work_date TEXT NOT NULL,
                old_status TEXT NOT NULL DEFAULT '',
                new_status TEXT NOT NULL,
                remark TEXT NOT NULL,
                admin_name TEXT NOT NULL,
                timestamp_ist TEXT NOT NULL
            )
        """)
        sa_row = conn.execute(
            "SELECT config_json FROM module_settings WHERE module_key = 'staff_attendance'"
        ).fetchone()
        if sa_row:
            try:
                sa_cfg = json.loads(sa_row[0] or "{}")
                if not isinstance(sa_cfg, dict):
                    sa_cfg = {}
            except Exception:
                sa_cfg = {}
            sa_changed = False
            if "cutoffTimeIst" not in sa_cfg:
                sa_cfg["cutoffTimeIst"] = "10:30"
                if sa_cfg.get("geofenceMeters") in (None, 250):
                    sa_cfg["geofenceMeters"] = 150
                sa_changed = True
            if "enforceGeofence" not in sa_cfg:
                sa_cfg["enforceGeofence"] = True
                sa_changed = True
            if "geofenceMeters" not in sa_cfg:
                sa_cfg["geofenceMeters"] = 150
                sa_changed = True
            if "plantLat" not in sa_cfg:
                sa_cfg["plantLat"] = 0
                sa_changed = True
            if "plantLng" not in sa_cfg:
                sa_cfg["plantLng"] = 0
                sa_changed = True
            if sa_changed:
                conn.execute(
                    "UPDATE module_settings SET config_json = ? WHERE module_key = 'staff_attendance'",
                    (json.dumps(sa_cfg, separators=(",", ":")),),
                )
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_leaves (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                staff_id TEXT NOT NULL,
                staff_name TEXT NOT NULL,
                department TEXT NOT NULL DEFAULT 'Plant Management',
                leave_type TEXT NOT NULL,
                from_date TEXT NOT NULL,
                to_date TEXT NOT NULL,
                total_days REAL NOT NULL DEFAULT 1,
                reason TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Pending',
                reviewed_by TEXT NOT NULL DEFAULT '',
                review_remarks TEXT NOT NULL DEFAULT '',
                created_at_ist TEXT NOT NULL,
                reviewed_at_ist TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS wip_handovers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                from_stage TEXT NOT NULL,
                to_stage TEXT NOT NULL,
                model_or_batch TEXT NOT NULL,
                sent_qty INTEGER NOT NULL,
                received_qty INTEGER NOT NULL DEFAULT 0,
                shop_strength INTEGER,
                remarks TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Pending',
                sent_by TEXT NOT NULL,
                sent_by_id TEXT NOT NULL DEFAULT '',
                sent_at_ist TEXT NOT NULL,
                confirmed_by TEXT NOT NULL DEFAULT '',
                confirmed_remarks TEXT NOT NULL DEFAULT '',
                confirmed_at_ist TEXT NOT NULL DEFAULT '',
                work_date TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_shop_ownership (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                shop_name TEXT NOT NULL,
                line_name TEXT NOT NULL DEFAULT 'General',
                shift_name TEXT NOT NULL DEFAULT 'AB',
                primary_staff_id TEXT NOT NULL,
                primary_staff_name TEXT NOT NULL,
                updated_by TEXT NOT NULL DEFAULT '',
                updated_at_ist TEXT NOT NULL DEFAULT '',
                UNIQUE(shop_name, line_name, shift_name)
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS staff_backup_assignments (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                ownership_id INTEGER NOT NULL,
                work_date TEXT NOT NULL,
                shop_name TEXT NOT NULL,
                line_name TEXT NOT NULL DEFAULT 'General',
                shift_name TEXT NOT NULL DEFAULT 'AB',
                primary_staff_id TEXT NOT NULL,
                primary_staff_name TEXT NOT NULL,
                backup_staff_id TEXT NOT NULL,
                backup_staff_name TEXT NOT NULL,
                reason TEXT NOT NULL DEFAULT '',
                assigned_by TEXT NOT NULL DEFAULT '',
                assigned_at_ist TEXT NOT NULL DEFAULT '',
                UNIQUE(ownership_id, work_date)
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS qc_rework_logs (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                defect_type TEXT NOT NULL,
                department TEXT NOT NULL,
                model_or_batch TEXT NOT NULL,
                qty INTEGER NOT NULL DEFAULT 1,
                remarks TEXT NOT NULL DEFAULT '',
                photo_url TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Pending Rework',
                logged_by TEXT NOT NULL,
                logged_at_ist TEXT NOT NULL,
                reworked_by TEXT NOT NULL DEFAULT '',
                reworked_at_ist TEXT NOT NULL DEFAULT '',
                rework_remarks TEXT NOT NULL DEFAULT '',
                cleared_by TEXT NOT NULL DEFAULT '',
                cleared_at_ist TEXT NOT NULL DEFAULT '',
                clear_remarks TEXT NOT NULL DEFAULT '',
                work_date TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS machine_downtime_logs (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                complaint_id INTEGER,
                machine_id TEXT NOT NULL,
                department TEXT NOT NULL,
                start_time_ist TEXT NOT NULL,
                start_ts INTEGER NOT NULL DEFAULT 0,
                fixed_time_ist TEXT NOT NULL DEFAULT '',
                fixed_ts INTEGER NOT NULL DEFAULT 0,
                total_minutes INTEGER NOT NULL DEFAULT 0,
                root_cause TEXT NOT NULL DEFAULT '',
                attended_by TEXT NOT NULL DEFAULT '',
                status TEXT NOT NULL DEFAULT 'Open',
                source TEXT NOT NULL DEFAULT 'Manual',
                logged_by TEXT NOT NULL DEFAULT '',
                work_date TEXT NOT NULL DEFAULT '',
                updated_at_ist TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS shift_handovers (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                department TEXT NOT NULL,
                shift_name TEXT NOT NULL DEFAULT 'Shift A',
                pending_jobs TEXT NOT NULL,
                machine_issues TEXT NOT NULL DEFAULT '',
                next_shift_priority TEXT NOT NULL,
                submitted_by TEXT NOT NULL,
                submitted_by_id TEXT NOT NULL DEFAULT '',
                submitted_at_ist TEXT NOT NULL,
                work_date TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS plant_notices (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                title TEXT NOT NULL,
                category TEXT NOT NULL DEFAULT 'Factory Circular',
                body TEXT NOT NULL,
                is_pinned INTEGER NOT NULL DEFAULT 0,
                posted_by TEXT NOT NULL,
                posted_by_id TEXT NOT NULL DEFAULT '',
                posted_at_ist TEXT NOT NULL,
                work_date TEXT NOT NULL DEFAULT ''
            )
        """)
        conn.execute("""
            CREATE TABLE IF NOT EXISTS plant_notice_reads (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                notice_id INTEGER NOT NULL,
                user_id TEXT NOT NULL,
                staff_name TEXT NOT NULL,
                department TEXT NOT NULL DEFAULT 'Plant Management',
                read_at_ist TEXT NOT NULL,
                UNIQUE(notice_id, user_id)
            )
        """)
        # Safe idempotent migrations for approver tracking on staff_leaves and department targeting on plant_notices
        lv_cols = {r[1] for r in conn.execute("PRAGMA table_info(staff_leaves)").fetchall()}
        if "approver_id" not in lv_cols:
            conn.execute("ALTER TABLE staff_leaves ADD COLUMN approver_id TEXT NOT NULL DEFAULT ''")
        if "approver_name" not in lv_cols:
            conn.execute("ALTER TABLE staff_leaves ADD COLUMN approver_name TEXT NOT NULL DEFAULT ''")
        nt_cols = {r[1] for r in conn.execute("PRAGMA table_info(plant_notices)").fetchall()}
        if "department" not in nt_cols:
            conn.execute("ALTER TABLE plant_notices ADD COLUMN department TEXT NOT NULL DEFAULT 'All Plant'")
        conn.commit()


def create_daily_backup():
    global _last_backup_date
    today = now_ist().strftime("%Y-%m-%d")
    if _last_backup_date == today:
        return
    if not os.path.exists(DB_PATH):
        return
    backup_file = os.path.join(BACKUP_DIR, f"triveni_ppc_{today}.db")
    if os.path.exists(backup_file):
        _last_backup_date = today
        return
    try:
        shutil.copy2(DB_PATH, backup_file)
        _last_backup_date = today
        files = sorted(
            [f for f in os.listdir(BACKUP_DIR) if f.startswith("triveni_ppc_") and f.endswith(".db")]
        )
        while len(files) > MAX_BACKUPS:
            os.remove(os.path.join(BACKUP_DIR, files.pop(0)))
    except Exception:
        pass


def get_doc(path="ppc/state"):
    with get_conn() as conn:
        row = conn.execute(
            "SELECT data, version, updated_at FROM docs WHERE path = ?", (path,)
        ).fetchone()
        if row:
            return json.loads(row[0]), row[1], row[2]
    return None, 0, None


def get_or_init_state():
    data, ver, upd = get_doc("ppc/state")
    if isinstance(data, dict):
        if not isinstance(data.get("users"), list) or not data["users"]:
            data["users"] = json.loads(json.dumps(DEFAULT_USERS))
        if not isinstance(data.get("roles"), list) or not data["roles"]:
            data["roles"] = json.loads(json.dumps(DEFAULT_ROLES))
        deploy_id = _get_deploy_id()
        if data.get("lastAnnouncedVersion") != deploy_id or (
            data.get("lastTgAnnouncedVersion") != deploy_id and (time.time() - _last_tg_auto_attempt >= 300)
        ):
            data, ver, upd = _ensure_app_update_announced(data, ver, upd)
        return data, ver, upd
    fresh = {
        "users": json.loads(json.dumps(DEFAULT_USERS)),
        "roles": json.loads(json.dumps(DEFAULT_ROLES)),
        "features": {
            "strictOverProductionBlock": True,
            "enableExtraProductionSection": True,
            "requireVerifiedForDownstream": False,
            "enablePowderColorShades": True,
            "enableBufferOpeningStock": True,
            "strict10CharLotFormat": True,
            "enableCustomShopNotes": True,
        },
        "customFields": [],
        "targets": [],
        "lots": [],
        "submissions": [],
        "extraProductions": [],
        "bufferStock": {},
        "audit": [],
        "notifications": [],
        "loginLogs": [],
        "telegram": {"botToken": "", "defaultChatId": "", "autoGroupUpdates": True},
        "lastAnnouncedVersion": _get_deploy_id(),
        "lastAnnouncedAt": now_ist().strftime("%d/%m/%Y, %I:%M %p"),
        "lastTgAnnouncedVersion": "",
        "lastTgAnnouncedAt": "",
    }
    fresh["notifications"].insert(0, {
        "id": f"appupd_{int(time.time()*1000)}",
        "type": "app_update",
        "title": APP_UPDATE_TITLE,
        "detail": f"v{APP_VERSION}\n{APP_UPDATE_NOTES}",
        "roles": None,
        "by": "System Update",
        "byId": "",
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [],
    })
    for u in fresh["users"]:
        if u.get("pin"):
            u["pinHash"] = generate_password_hash(str(u["pin"]))
            u["pin"] = ""
    ver, upd = save_doc("ppc/state", fresh)
    return fresh, ver, upd


def get_version(path="ppc/state"):
    with get_conn() as conn:
        row = conn.execute("SELECT version FROM docs WHERE path = ?", (path,)).fetchone()
        return row[0] if row else 0


def save_doc(path, payload):
    now_str = now_ist().isoformat(timespec="seconds")
    raw_json = json.dumps(payload, separators=(",", ":"))
    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute("SELECT version FROM docs WHERE path = ?", (path,)).fetchone()
        new_ver = (row[0] + 1) if row else 1
        conn.execute(
            "INSERT OR REPLACE INTO docs (path, data, version, updated_at) VALUES (?, ?, ?, ?)",
            (path, raw_json, new_ver, now_str),
        )
        conn.commit()
    create_daily_backup()
    return new_ver, now_str


def clean_phone(val):
    return re.sub(r"[^0-9]", "", str(val or ""))


def save_tg_link(login_id, chat_id):
    lid = str(login_id or "").strip().lower()
    cid = str(chat_id or "").strip()
    if not lid or not _is_private_chat_id(cid):
        return
    now_str = now_ist().isoformat(timespec="seconds")
    with get_conn() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO tg_links (login_id, chat_id, updated_at) VALUES (?, ?, ?)",
            (lid, cid, now_str),
        )
        conn.commit()


def get_tg_link(login_id):
    lid = str(login_id or "").strip().lower()
    if not lid:
        return ""
    with get_conn() as conn:
        row = conn.execute("SELECT chat_id FROM tg_links WHERE login_id = ?", (lid,)).fetchone()
        return str(row[0]).strip() if row else ""


def _verify_user_pin(user, pin_plain):
    pin_str = str(pin_plain or "").strip()
    if not pin_str:
        return False
    pin_hash = str(user.get("pinHash", "")).strip()
    if pin_hash:
        try:
            if check_password_hash(pin_hash, pin_str):
                return True
        except Exception:
            pass
    legacy_pin = str(user.get("pin", "")).strip()
    if legacy_pin and legacy_pin == pin_str:
        # Seamless upgrade to hashed password
        user["pinHash"] = generate_password_hash(pin_str)
        user["pin"] = ""
        return True
    return False


def _set_user_pin(user, new_pin_plain):
    user["pinHash"] = generate_password_hash(str(new_pin_plain).strip())
    user["pin"] = ""


def _sanitize_user(u):
    out = dict(u)
    out.pop("pinHash", None)
    out["pin"] = ""
    return out


def _sanitize_state(data):
    if not isinstance(data, dict):
        return data
    out = dict(data)
    if isinstance(out.get("users"), list):
        out["users"] = [_sanitize_user(u) for u in out["users"]]
    if isinstance(out.get("telegram"), dict):
        tg = dict(out["telegram"])
        has_tok = bool(str(tg.get("botToken", "")).strip() or os.environ.get("TELEGRAM_BOT_TOKEN", "").strip())
        tg["configured"] = has_tok
        tg["autoGroupUpdates"] = (tg.get("autoGroupUpdates", True) is not False)
        tg["botToken"] = ""
        out["telegram"] = tg
    out["appVersion"] = APP_VERSION
    out["appUpdateTitle"] = APP_UPDATE_TITLE
    out["appUpdateNotes"] = APP_UPDATE_NOTES
    ai_cfg = out.get("ai") if isinstance(out.get("ai"), dict) else {}
    env_gem = os.environ.get("GEMINI_API_KEY", "").strip()
    saved_gem = str(ai_cfg.get("geminiApiKey", "")).strip()
    out["ai"] = {
        "configured": bool(env_gem or saved_gem),
        "source": "env" if env_gem else ("admin" if saved_gem else ""),
        "geminiApiKey": "",
    }
    return out


def _get_current_user(data):
    uid = session.get("user_id")
    if not uid or not isinstance(data, dict):
        return None
    for u in data.get("users", []):
        if u.get("id") == uid and not u.get("blocked") and not u.get("pending"):
            return u
    return None


def _user_has_perm(data, user, perm_key):
    if not user:
        return False
    if user.get("role") == "admin":
        return True
    roles = data.get("roles") or DEFAULT_ROLES
    role_obj = next((r for r in roles if r.get("key") == user.get("role")), None)
    if not role_obj:
        role_obj = next((r for r in DEFAULT_ROLES if r.get("key") == user.get("role")), None)
    if not role_obj or not isinstance(role_obj.get("perms"), dict):
        return False
    perms = role_obj["perms"]
    if perm_key in perms:
        return bool(perms[perm_key])
    if perm_key in ("viewMembers", "approveMembers", "modifyMembers"):
        return bool(perms.get("manageMembers"))
    return False


def _preserve_secrets_on_put(existing, incoming, actor):
    """Preserve password hashes & telegram botToken when frontend sends sanitized/empty values."""
    if not isinstance(existing, dict):
        return incoming
    ex_users = {u.get("id"): u for u in (existing.get("users") or []) if isinstance(u, dict)}
    ex_users_by_lid = {str(u.get("loginId", "")).lower(): u for u in (existing.get("users") or []) if isinstance(u, dict)}

    can_edit_any_user = bool(actor and (actor.get("role") == "admin" or _user_has_perm(existing, actor, "modifyMembers")))
    can_approve_user = bool(actor and (actor.get("role") == "admin" or _user_has_perm(existing, actor, "approveMembers")))

    if can_edit_any_user:
        new_users = []
        for u in (incoming.get("users") or []):
            if not isinstance(u, dict):
                continue
            u_copy = dict(u)
            prev = ex_users.get(u_copy.get("id")) or ex_users_by_lid.get(str(u_copy.get("loginId", "")).lower())
            # Non-admin with modifyMembers cannot modify or elevate to admin
            if actor and actor.get("role") != "admin":
                if prev and prev.get("role") == "admin":
                    new_users.append(dict(prev))
                    continue
                if str(u_copy.get("role", "")).strip().lower() == "admin":
                    u_copy["role"] = prev.get("role", "supervisor") if prev else "supervisor"
            raw_pin = str(u_copy.get("pin", "")).strip()
            if raw_pin:
                _set_user_pin(u_copy, raw_pin)
            elif prev:
                if prev.get("pinHash"):
                    u_copy["pinHash"] = prev["pinHash"]
                    u_copy["pin"] = ""
                elif prev.get("pin"):
                    _set_user_pin(u_copy, prev["pin"])
                if not u_copy.get("line") and prev.get("line") in ("body", "door", "both"):
                    if actor and actor.get("role") not in ("admin", "manager"):
                        u_copy["line"] = prev["line"]
            if u_copy.get("line") not in ("body", "door", "both"):
                u_copy["line"] = ""
            new_users.append(u_copy)
        incoming["users"] = new_users
    else:
        # Preserve server users list; allow self-profile fields and (if approveMembers) pending approval/rejection only
        in_by_id = {u.get("id"): u for u in (incoming.get("users") or []) if isinstance(u, dict) and u.get("id")}
        actor_id = actor.get("id") if actor else None
        preserved_users = []
        for ex_u in (existing.get("users") or []):
            if not isinstance(ex_u, dict):
                continue
            uid_k = ex_u.get("id")
            in_u = in_by_id.get(uid_k)
            if can_approve_user and ex_u.get("pending"):
                if in_u is None:
                    # Pending registration was rejected/removed by approver
                    continue
                u_copy = dict(ex_u)
                if in_u.get("pending") is False:
                    u_copy["pending"] = False
                preserved_users.append(u_copy)
                continue
            u_copy = dict(ex_u)
            if uid_k == actor_id and isinstance(in_u, dict):
                for self_field in ("name", "designation", "plant", "responsibility", "mobile", "shift", "department", "avatar", "aiLang", "aiVoice"):
                    if self_field in in_u:
                        u_copy[self_field] = in_u[self_field]
                in_line = str(in_u.get("line", "") or "").strip().lower()
                if in_line in ("body", "door", "both"):
                    if actor.get("role") in ("admin", "manager") or not u_copy.get("line"):
                        u_copy["line"] = in_line
            preserved_users.append(u_copy)
        incoming["users"] = preserved_users

    # Preserve Telegram botToken if incoming is blank (unless Admin explicitly clears via /api/telegram/config)
    ex_tg = existing.get("telegram") if isinstance(existing.get("telegram"), dict) else {}
    in_tg = incoming.get("telegram") if isinstance(incoming.get("telegram"), dict) else {}
    if actor and actor.get("role") != "admin":
        incoming["telegram"] = ex_tg
    else:
        if not str(in_tg.get("botToken", "")).strip() and ex_tg.get("botToken"):
            in_tg["botToken"] = ex_tg["botToken"]
        in_tg.pop("configured", None)
        if "autoGroupUpdates" not in in_tg:
            in_tg["autoGroupUpdates"] = (ex_tg.get("autoGroupUpdates", True) is not False)
        else:
            in_tg["autoGroupUpdates"] = bool(in_tg.get("autoGroupUpdates"))
        incoming["telegram"] = in_tg
    if existing.get("lastAnnouncedVersion"):
        incoming["lastAnnouncedVersion"] = existing["lastAnnouncedVersion"]
    if existing.get("lastAnnouncedAt"):
        incoming["lastAnnouncedAt"] = existing["lastAnnouncedAt"]
    if existing.get("lastTgAnnouncedVersion"):
        incoming["lastTgAnnouncedVersion"] = existing["lastTgAnnouncedVersion"]
    if existing.get("lastTgAnnouncedAt"):
        incoming["lastTgAnnouncedAt"] = existing["lastTgAnnouncedAt"]

    # Preserve Gemini API key when incoming is blank (unless Admin clears via /api/ai/config)
    ex_ai = existing.get("ai") if isinstance(existing.get("ai"), dict) else {}
    in_ai = incoming.get("ai") if isinstance(incoming.get("ai"), dict) else {}
    if actor and actor.get("role") != "admin":
        if ex_ai:
            incoming["ai"] = ex_ai
        else:
            incoming.pop("ai", None)
    else:
        kept_key = str(in_ai.get("geminiApiKey", "")).strip() or str(ex_ai.get("geminiApiKey", "")).strip()
        incoming["ai"] = {"geminiApiKey": kept_key}

    # Non-admins cannot alter role hierarchy
    if actor and actor.get("role") != "admin" and isinstance(existing.get("roles"), list):
        incoming["roles"] = existing["roles"]

    return incoming


def _merge_concurrent_lists(existing, incoming, list_keys):
    """If another device saved while this client was editing, preserve items added by the other device."""
    for key in list_keys:
        ex_list = existing.get(key)
        in_list = incoming.get(key)
        if not isinstance(ex_list, list) or not isinstance(in_list, list):
            continue
        in_ids = {item.get("id") for item in in_list if isinstance(item, dict) and item.get("id")}
        extras = [item for item in ex_list if isinstance(item, dict) and item.get("id") and item.get("id") not in in_ids]
        if extras:
            incoming[key] = extras + in_list


@app.after_request
def add_headers(response):
    if request.path.startswith("/api/"):
        response.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    return response


@app.route("/")
def index():
    _maybe_auto_announce_update(on_startup=False)
    resp = send_from_directory(BASE_DIR, "index.html")
    resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    resp.headers["Pragma"] = "no-cache"
    resp.headers["Expires"] = "0"
    return resp


@app.route("/manifest.json")
def manifest_file():
    resp = send_from_directory(BASE_DIR, "manifest.json", mimetype="application/manifest+json")
    resp.headers["Cache-Control"] = "no-cache"
    return resp


@app.route("/sw.js")
def sw_file():
    resp = send_from_directory(BASE_DIR, "sw.js", mimetype="application/javascript")
    resp.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    return resp


_CACHED_FALLBACK_ICON = None


@app.route("/icon.png")
def icon_file():
    global _CACHED_FALLBACK_ICON
    if os.path.exists(os.path.join(BASE_DIR, "icon.png")):
        return send_from_directory(BASE_DIR, "icon.png", mimetype="image/png")
    if _CACHED_FALLBACK_ICON is None:
        try:
            with open(os.path.join(BASE_DIR, "index.html"), "r", encoding="utf-8") as f:
                m = re.search(r'const LOGO_DATA_URI = "data:image/png;base64,([^"]+)"', f.read())
            if m:
                _CACHED_FALLBACK_ICON = base64.b64decode(m.group(1))
            else:
                _CACHED_FALLBACK_ICON = b""
        except Exception:
            _CACHED_FALLBACK_ICON = b""
    if _CACHED_FALLBACK_ICON:
        resp = Response(_CACHED_FALLBACK_ICON, mimetype="image/png")
        resp.headers["Cache-Control"] = "public, max-age=86400"
        return resp
    return "", 404


@app.route("/api/health", methods=["GET"])
def api_health():
    _, current_v, updated_at = get_doc("ppc/state")
    backup_count = len(os.listdir(BACKUP_DIR)) if os.path.exists(BACKUP_DIR) else 0
    return jsonify({
        "status": "ok",
        "version": current_v,
        "updated_at": updated_at,
        "backups": backup_count
    })


@app.route("/api/public/roles", methods=["GET"])
def api_public_roles():
    data, _, _ = get_or_init_state()
    roles = data.get("roles") or DEFAULT_ROLES
    return jsonify({"roles": roles, "aiEnabled": is_module_enabled("ai_assistant")})


@app.route("/api/telegram/check-link", methods=["GET"])
def api_telegram_check_link():
    login_id = re.sub(r"\s+", "", str(request.args.get("loginId", "")).strip().lower())
    if not login_id:
        return jsonify({"linked": False})
    cid = get_tg_link(login_id)
    if not _is_private_chat_id(cid):
        tok, _ = _get_telegram_config()
        if tok:
            cid = _lookup_private_chat_id(tok, login_id)
            if cid:
                save_tg_link(login_id, cid)
    return jsonify({"linked": bool(_is_private_chat_id(cid))})


# ---------------- SERVER-SIDE AUTHENTICATION ----------------

@app.route("/api/auth/me", methods=["GET"])
def api_auth_me():
    data, current_v, _ = get_or_init_state()
    u = _get_current_user(data)
    if not u:
        return jsonify({"authenticated": False, "user": None, "v": current_v})
    return jsonify({"authenticated": True, "user": _sanitize_user(u), "v": current_v})


@app.route("/api/auth/login", methods=["POST"])
def api_auth_login():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()
    pin = str(body.get("pin", "")).strip()
    device = str(body.get("device", "Web")).strip()[:30]
    if not login_id or not pin:
        return jsonify({"error": "Enter User ID and Password."}), 400

    data, _, _ = get_or_init_state()
    user = next((u for u in data.get("users", []) if str(u.get("loginId", "")).strip().lower() == login_id), None)
    if not user or not _verify_user_pin(user, pin):
        return jsonify({"error": "Invalid User ID or Password."}), 401
    if user.get("pending"):
        return jsonify({"error": "Account is pending Admin/Manager approval."}), 403
    if user.get("blocked"):
        return jsonify({"error": "Account disabled."}), 403

    now_str = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p")
    user["lastLogin"] = now_str
    logs = data.get("loginLogs") if isinstance(data.get("loginLogs"), list) else []
    logs.insert(0, {
        "id": f"lg_{int(time.time()*1000)}",
        "userId": user.get("id"),
        "loginId": user.get("loginId"),
        "name": user.get("name"),
        "role": user.get("role"),
        "at": now_str,
        "date": now_ist().strftime("%Y-%m-%d"),
        "device": device or "Web",
    })
    data["loginLogs"] = logs[:100]
    new_v, _ = save_doc("ppc/state", data)

    session.permanent = True
    session["user_id"] = user.get("id")
    session["role"] = user.get("role")
    return jsonify({"ok": True, "user": _sanitize_user(user), "v": new_v})


@app.route("/api/auth/logout", methods=["POST"])
def api_auth_logout():
    session.clear()
    return jsonify({"ok": True})


@app.route("/api/auth/reg-otp/send", methods=["POST"])
def api_reg_otp_send():
    body = request.get_json(silent=True) or {}
    login_id = re.sub(r"\s+", "", str(body.get("loginId", "")).strip().lower())
    name = str(body.get("name", "")).strip()
    mobile = clean_phone(body.get("mobile", ""))
    if not login_id or len(mobile) < 10:
        return jsonify({"error": "Enter valid User ID and 10-digit Mobile No."}), 400

    data, _, _ = get_or_init_state()
    if any(str(u.get("loginId", "")).strip().lower() == login_id for u in data.get("users", [])):
        return jsonify({"error": f"User ID '{login_id}' is already taken."}), 409

    token, _ = _get_telegram_config()
    chat_id = get_tg_link(login_id)
    if token and not _is_private_chat_id(chat_id):
        chat_id = _lookup_private_chat_id(token, login_id)
        if chat_id:
            save_tg_link(login_id, chat_id)

    if token and not _is_private_chat_id(chat_id):
        return jsonify({"error": "Link @TriveniUnit5Bot first and tap Start."}), 400

    otp_code = str(secrets.randbelow(900000) + 100000)
    expires_at = int(time.time()) + OTP_TTL_SECONDS
    now_str = now_ist().strftime("%H:%M:%S")
    mob10 = mobile[-10:]

    with get_conn() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO reg_otps (login_id, mobile, code, verified, expires_at, created_at) VALUES (?, ?, ?, 0, ?, ?)",
            (login_id, mob10, otp_code, expires_at, now_str),
        )
        conn.commit()

    if token and _is_private_chat_id(chat_id):
        msg = (
            f"Triveni Almirah PPC — Registration OTP\n\n"
            f"Name: {name or login_id}\n"
            f"User ID: {login_id}\n"
            f"Mobile: +91 {mob10}\n"
            f"OTP: {otp_code}\n\n"
            f"Valid for 10 minutes. Enter this code in the app to verify your mobile number."
        )
        _send_telegram_async(token, chat_id, msg)

    return jsonify({"ok": True, "expiresInSec": OTP_TTL_SECONDS})


@app.route("/api/auth/reg-otp/verify", methods=["POST"])
def api_reg_otp_verify():
    body = request.get_json(silent=True) or {}
    login_id = re.sub(r"\s+", "", str(body.get("loginId", "")).strip().lower())
    mobile = clean_phone(body.get("mobile", ""))
    otp = str(body.get("otp", "")).strip()
    if not login_id or len(mobile) < 10 or len(otp) != 6:
        return jsonify({"error": "Enter the 6-digit OTP sent to Telegram."}), 400

    now_ts = int(time.time())
    mob10 = mobile[-10:]
    with get_conn() as conn:
        row = conn.execute(
            "SELECT mobile, code, expires_at FROM reg_otps WHERE login_id = ?", (login_id,)
        ).fetchone()
        if not row:
            return jsonify({"error": "No active OTP found. Tap Send OTP first."}), 400
        if now_ts > row[2]:
            conn.execute("DELETE FROM reg_otps WHERE login_id = ?", (login_id,))
            conn.commit()
            return jsonify({"error": "OTP expired. Tap Resend OTP."}), 400
        if row[0] != mob10:
            return jsonify({"error": "Mobile number changed. Tap Resend OTP."}), 400
        if row[1] != otp:
            return jsonify({"error": "Incorrect OTP. Please check Telegram and try again."}), 400
        conn.execute("UPDATE reg_otps SET verified = 1 WHERE login_id = ?", (login_id,))
        conn.commit()
    return jsonify({"ok": True, "verified": True})


@app.route("/api/auth/register", methods=["POST"])
def api_auth_register():
    body = request.get_json(silent=True) or {}
    name = str(body.get("name", "")).strip()
    mobile = clean_phone(body.get("mobile", ""))
    login_id = re.sub(r"\s+", "", str(body.get("loginId", "")).strip().lower())
    pin = str(body.get("pin", "")).strip()
    shop = str(body.get("shop", "all")).strip() or "all"
    department = str(body.get("department", "")).strip()[:80]
    role = str(body.get("role", "supervisor")).strip().lower() or "supervisor"
    line = str(body.get("line", "")).strip().lower()
    if line not in ("body", "door", "both"):
        line = ""
    tg_id = str(body.get("telegramChatId", "")).strip()
    if not _is_private_chat_id(tg_id):
        tg_id = get_tg_link(login_id)
        if not tg_id:
            tok, _ = _get_telegram_config()
            if tok:
                tg_id = _lookup_private_chat_id(tok, login_id)
                if tg_id:
                    save_tg_link(login_id, tg_id)

    if not name or len(mobile) < 10 or not login_id:
        return jsonify({"error": "Enter Full Name, 10-digit Mobile No., and User ID."}), 400
    tok_cfg, _ = _get_telegram_config()
    if tok_cfg and not _is_private_chat_id(tg_id):
        return jsonify({"error": "Link @TriveniUnit5Bot first and tap Start before registering."}), 400
    if not body.get("joinedGroup"):
        return jsonify({"error": "Please join the Plant Telegram Group first."}), 400
    if tok_cfg:
        now_ts = int(time.time())
        with get_conn() as conn:
            otp_row = conn.execute(
                "SELECT mobile, verified, expires_at FROM reg_otps WHERE login_id = ?", (login_id,)
            ).fetchone()
        if not otp_row or otp_row[1] != 1 or otp_row[0] != mobile[-10:] or now_ts > otp_row[2]:
            return jsonify({"error": "Verify your mobile number with Telegram OTP first."}), 400
    if len(pin) < 4:
        return jsonify({"error": "Password must be at least 4 characters."}), 400
    if role == "admin":
        role = "supervisor"

    data, _, _ = get_or_init_state()
    if any(str(u.get("loginId", "")).strip().lower() == login_id for u in data.get("users", [])):
        return jsonify({"error": f"User ID '{login_id}' is already taken."}), 409

    new_user = {
        "id": f"id_{int(time.time()*1000)}_{secrets.token_hex(2)}",
        "loginId": login_id,
        "name": name,
        "mobile": mobile,
        "telegramChatId": tg_id,
        "role": role,
        "shop": shop,
        "department": department,
        "line": line,
        "shift": "AB",
        "responsibility": f"Self-Registered ({role})",
        "blocked": False,
        "pending": True,
    }
    _set_user_pin(new_user, pin)
    data.setdefault("users", []).append(new_user)

    now_str = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p")
    data.setdefault("audit", []).insert(0, {
        "id": f"aud_{int(time.time()*1000)}",
        "at": now_str,
        "by": f"{name} ({role})",
        "action": "Self-Registered",
        "shop": "Members",
        "ref": login_id,
        "detail": f"{name} · Mob {mobile} (Pending Approval)",
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_{int(time.time()*1000)}",
        "type": "member_reg",
        "title": "Approve Member Registration",
        "detail": f"{name} ({role.upper()}) · ID: {login_id} · Mob: {mobile}",
        "roles": ["admin", "manager"],
        "by": name,
        "byId": new_user["id"],
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [],
    })
    data["notifications"] = data["notifications"][:80]
    save_doc("ppc/state", data)
    with get_conn() as conn:
        conn.execute("DELETE FROM reg_otps WHERE login_id = ?", (login_id,))
        conn.commit()
    return jsonify({"ok": True, "loginId": login_id})


@app.route("/api/auth/change-password", methods=["POST"])
def api_auth_change_password():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401

    body = request.get_json(silent=True) or {}
    target_id = str(body.get("targetUserId", "")).strip() or actor.get("id")
    old_pin = str(body.get("oldPin", "")).strip()
    new_pin = str(body.get("newPin", "")).strip()
    if len(new_pin) < 4:
        return jsonify({"error": "New password must be at least 4 characters."}), 400

    is_self = (target_id == actor.get("id"))
    target = next((u for u in data.get("users", []) if u.get("id") == target_id), None)
    if not target:
        return jsonify({"error": "Member not found."}), 404
    if not is_self:
        can_reset_other = (actor.get("role") == "admin") or (
            _user_has_perm(data, actor, "modifyMembers") and target.get("role") != "admin"
        )
        if not can_reset_other:
            return jsonify({"error": "Permission denied to reset this member's password."}), 403

    if is_self and not _verify_user_pin(target, old_pin):
        return jsonify({"error": "Current password is incorrect."}), 400

    _set_user_pin(target, new_pin)
    data.setdefault("audit", []).insert(0, {
        "id": f"pwd_{int(time.time()*1000)}",
        "at": now_ist().strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Password Changed" if is_self else "Admin Reset Password",
        "shop": "Account",
        "ref": target.get("name"),
        "detail": "Password updated securely",
    })
    data["audit"] = data["audit"][:350]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "v": new_v})


@app.route("/api/auth/set-line", methods=["POST"])
def api_auth_set_line():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401
    body = request.get_json(silent=True) or {}
    chosen = str(body.get("line", "")).strip().lower()
    if chosen not in ("body", "door", "both"):
        return jsonify({"error": "Select Body Line, Door Line, or Both Lines."}), 400
    cur_line = str(actor.get("line", "") or "").strip().lower()
    if actor.get("role") not in ("admin", "manager") and cur_line in ("body", "door", "both"):
        return jsonify({"error": "Working line is already saved in your profile. Contact Admin/Manager to change it."}), 403

    actor["line"] = chosen
    line_txt = "Body Line" if chosen == "body" else ("Door Line" if chosen == "door" else "Both Lines")
    shop_txt = str(actor.get("shop", "all") or "all").upper()
    now_str = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p")
    data.setdefault("audit", []).insert(0, {
        "id": f"ln_{int(time.time()*1000)}",
        "at": now_str,
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Working Line Selected",
        "shop": shop_txt,
        "ref": actor.get("loginId", ""),
        "detail": line_txt,
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_ln_{int(time.time()*1000)}",
        "type": "member",
        "title": "Working Line Selected",
        "detail": f"{actor.get('name')} · Shop: {shop_txt} · {line_txt}",
        "roles": None,
        "by": actor.get("name", "Member"),
        "byId": actor.get("id", ""),
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "user": _sanitize_user(actor), "v": new_v})


@app.route("/api/members/<member_id>", methods=["PUT", "POST"])
def api_update_member(member_id):
    """Atomic, RBAC-protected endpoint to modify an existing member's details, role, or department."""
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Authentication required. Please sign in again."}), 401
    if actor.get("role") != "admin" and not _user_has_perm(data, actor, "modifyMembers"):
        return jsonify({"error": "Permission denied. Only Admin or authorized roles can modify members."}), 403

    target = next((u for u in (data.get("users") or []) if isinstance(u, dict) and u.get("id") == member_id), None)
    if not target:
        return jsonify({"error": "Member not found."}), 404
    if actor.get("role") != "admin" and target.get("role") == "admin":
        return jsonify({"error": "Only Admin can modify an Admin account."}), 403

    body = request.get_json(silent=True) or {}
    nm = str(body.get("name", target.get("name", ""))).strip()[:100]
    lid = re.sub(r"\s+", "", str(body.get("loginId", target.get("loginId", ""))).strip().lower())[:50]
    mob = clean_phone(body.get("mobile", target.get("mobile", "")))
    new_pin = str(body.get("pin", "") or "").strip()
    new_role = str(body.get("role", target.get("role", "supervisor"))).strip().lower()
    new_blocked = bool(body.get("blocked", target.get("blocked", False)))
    new_dept = str(body.get("department", target.get("department", "")) or "").strip()[:80]
    new_shop = str(body.get("shop", target.get("shop", "all")) or "all").strip()[:40]
    new_line = str(body.get("line", target.get("line", "")) or "").strip().lower()
    new_tg = str(body.get("telegramChatId", target.get("telegramChatId", "")) or "").strip()[:40]
    new_desig = str(body.get("designation", target.get("designation", "")) or "").strip()[:80]
    new_resp = str(body.get("responsibility", target.get("responsibility", "")) or "").strip()[:140]

    if not nm or not lid:
        return jsonify({"error": "Full Name and Login User ID are required."}), 400
    if new_pin and len(new_pin) < 4:
        return jsonify({"error": "New Password must be at least 4 characters."}), 400
    if any(
        isinstance(x, dict) and x.get("id") != member_id and str(x.get("loginId", "")).strip().lower() == lid
        for x in (data.get("users") or [])
    ):
        return jsonify({"error": f"User ID '{lid}' is already taken."}), 409

    is_self = (target.get("id") == actor.get("id"))
    if is_self:
        new_role = str(target.get("role", "admin")).strip().lower()
        new_blocked = False
    else:
        if actor.get("role") != "admin" and new_role == "admin":
            return jsonify({"error": "Only Admin can assign the Admin role."}), 403
        valid_role_keys = {str(r.get("key", "")).strip().lower() for r in (data.get("roles") or DEFAULT_ROLES) if isinstance(r, dict)}
        if new_role not in valid_role_keys:
            return jsonify({"error": f"Invalid role '{new_role}'."}), 400

    if new_line not in ("body", "door", "both"):
        new_line = ""

    target["name"] = nm
    target["loginId"] = lid
    target["mobile"] = mob
    if new_pin:
        _set_user_pin(target, new_pin)
    target["role"] = new_role
    target["blocked"] = new_blocked
    target["department"] = new_dept
    target["shop"] = new_shop
    target["line"] = new_line
    target["telegramChatId"] = new_tg
    target["designation"] = new_desig
    target["responsibility"] = new_resp

    now_dt = now_ist()
    dept_lbl = _staff_department_label(target)
    data.setdefault("audit", []).insert(0, {
        "id": f"mb_{int(time.time()*1000)}",
        "at": now_dt.strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Member Modified",
        "shop": dept_lbl,
        "ref": lid,
        "detail": f"{nm} ({new_role.upper()}) · {dept_lbl}{' · Blocked' if new_blocked else ''}",
    })
    data["audit"] = data["audit"][:350]
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_mb_{int(time.time()*1000)}",
        "type": "member",
        "title": "Member Updated",
        "detail": f"{nm} ({new_role.upper()}) · {dept_lbl}",
        "roles": None,
        "by": actor.get("name", "Admin"),
        "byId": actor.get("id", ""),
        "at": now_dt.strftime("%I:%M %p"),
        "date": now_dt.strftime("%Y-%m-%d"),
        "readBy": [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "user": _sanitize_user(target), "v": new_v})


# ---------------- DATA & ATOMIC SUBMISSION ENDPOINTS ----------------

@app.route("/api/data", methods=["GET"])
def api_data():
    client_v = request.args.get("v", -1, type=int)
    data, current_v, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        # Unauthenticated clients only receive non-sensitive role list for registration dropdown
        public_doc = {
            "roles": data.get("roles", DEFAULT_ROLES),
            "users": [],
            "lots": [],
            "targets": [],
            "submissions": [],
            "extraProductions": [],
            "bufferStock": {},
            "notifications": [],
            "loginLogs": [],
            "telegram": {"configured": False, "defaultChatId": ""},
        }
        return jsonify({"v": 0, "authenticated": False, "docs": {"ppc/state": public_doc}})
    if client_v == current_v:
        return jsonify({"v": current_v, "authenticated": True})
    return jsonify({"v": current_v, "authenticated": True, "docs": {"ppc/state": _sanitize_state(data)}})


@app.route("/api/doc", methods=["PUT"])
def api_doc():
    path = request.args.get("path", "ppc/state").strip()
    if path not in ALLOWED_PATHS:
        return jsonify({"error": "Invalid document path"}), 400
    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return jsonify({"error": "Invalid JSON payload"}), 400

    existing, current_v, _ = get_or_init_state()
    actor = _get_current_user(existing)
    if not actor:
        return jsonify({"error": "Authentication required. Please sign in again."}), 401

    base_v = request.args.get("base_v", type=int)
    force_replace = request.args.get("force", "0") == "1"

    payload = _preserve_secrets_on_put(existing, payload, actor)

    # Conflict-free merge: if another device saved newer records, keep both!
    if base_v is not None and base_v < current_v and not force_replace:
        _merge_concurrent_lists(
            existing,
            payload,
            ["submissions", "extraProductions", "lots", "targets", "notifications", "loginLogs", "audit"],
        )

    new_ver, updated_at = save_doc("ppc/state", payload)
    return jsonify({"v": new_ver, "updated_at": updated_at, "ok": True})


@app.route("/api/submissions", methods=["POST"])
def api_create_submission():
    """Conflict-free atomic endpoint for shop report submissions (also used by offline queue)."""
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401
    if not _user_has_perm(data, actor, "submitReports"):
        return jsonify({"error": "Your role does not have permission to submit shop reports."}), 403

    body = request.get_json(silent=True) or {}
    sub = body.get("submission")
    if not isinstance(sub, dict) or not sub.get("id") or not sub.get("shop") or not sub.get("model"):
        return jsonify({"error": "Invalid submission payload."}), 400
    actor_role = str(actor.get("role", "")).lower()
    actor_shop = str(actor.get("shop", "all") or "all").lower()
    if actor_role not in ("admin", "incharge") and actor_shop != "all" and actor_shop != str(sub.get("shop", "")).lower():
        return jsonify({"error": "You can only submit reports for your assigned shop."}), 403
    actor_line = str(actor.get("line", "") or "").strip().lower()
    sub_b = _ai_whole(sub.get("bodyQty"))
    sub_d = _ai_whole(sub.get("doorQty"))
    if actor_role not in ("admin", "incharge"):
        if actor_role == "supervisor" and actor_line not in ("body", "door", "both"):
            return jsonify({"error": "Please select your working line first before submitting reports."}), 403
        if actor_line == "body" and sub_d > 0:
            return jsonify({"error": "Your profile is assigned to Body Line only. Door Qty must be 0."}), 403
        if actor_line == "door" and sub_b > 0:
            return jsonify({"error": "Your profile is assigned to Door Line only. Body Qty must be 0."}), 403

    subs = data.setdefault("submissions", [])
    # Deduplicate by id (safe for offline queue retries!)
    if not any(s.get("id") == sub.get("id") for s in subs if isinstance(s, dict)):
        sub["submittedBy"] = actor.get("name", sub.get("submittedBy", ""))
        subs.insert(0, sub)

        audit_item = body.get("audit")
        if isinstance(audit_item, dict):
            data.setdefault("audit", []).insert(0, audit_item)
            data["audit"] = data["audit"][:350]

        notif_item = body.get("notification")
        if isinstance(notif_item, dict):
            data.setdefault("notifications", []).insert(0, notif_item)
            data["notifications"] = data["notifications"][:80]

        new_v, _ = save_doc("ppc/state", data)
        return jsonify({"ok": True, "v": new_v, "id": sub["id"]})
    return jsonify({"ok": True, "v": get_version("ppc/state"), "id": sub["id"], "duplicate": True})


@app.route("/api/submissions/<sub_id>/verify", methods=["POST"])
def api_verify_submission(sub_id):
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor:
        return jsonify({"error": "Please sign in first."}), 401
    if not _user_has_perm(data, actor, "verifyReports"):
        return jsonify({"error": "Your role does not have permission to verify reports."}), 403

    target = next((s for s in data.get("submissions", []) if s.get("id") == sub_id), None)
    if not target:
        return jsonify({"error": "Submission not found."}), 404
    if target.get("verified"):
        return jsonify({"ok": True, "v": get_version("ppc/state")})

    now_str = now_ist().strftime("%d/%m/%Y, %I:%M:%S %p")
    target["verified"] = True
    target["verifiedBy"] = actor.get("name", "")
    target["verifiedAt"] = now_str
    data.setdefault("audit", []).insert(0, {
        "id": f"ver_{int(time.time()*1000)}",
        "at": now_str,
        "by": f"{actor.get('name')} ({actor.get('role')})",
        "action": "Verified",
        "shop": target.get("shopName", target.get("shop", "")),
        "ref": target.get("lotNo") if target.get("lotNo") not in ("", "—", None) else target.get("model", ""),
        "detail": f"B:{target.get('bodyQty',0)}/D:{target.get('doorQty',0)}",
    })
    data["audit"] = data["audit"][:350]
    v_ref = target.get("lotNo") if target.get("lotNo") not in ("", "—", None) else target.get("model", "")
    v_shop = target.get("shopName", target.get("shop", ""))
    v_detail = f"{v_shop} · {v_ref} (Shift {target.get('shift','')}) · B:{target.get('bodyQty',0)}/D:{target.get('doorQty',0)}"
    data.setdefault("notifications", []).insert(0, {
        "id": f"nf_ver_{int(time.time()*1000)}",
        "type": "verify",
        "title": "Report Verified",
        "detail": v_detail,
        "roles": None,
        "by": actor.get("name", "Manager"),
        "byId": actor.get("id", ""),
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [actor.get("id", "")],
    })
    data["notifications"] = data["notifications"][:80]
    new_v, _ = save_doc("ppc/state", data)
    return jsonify({"ok": True, "v": new_v})


# ---------------- OTP RESET ENDPOINTS ----------------

@app.route("/api/otp/request", methods=["POST"])
def api_otp_request():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()
    name = str(body.get("name", "")).strip().lower()
    mobile = clean_phone(body.get("mobile", ""))

    if not login_id or not name or len(mobile) < 10:
        return jsonify({"error": "Enter User ID, Full Name, and 10-digit Mobile No."}), 400

    data, _, _ = get_or_init_state()
    users = (data or {}).get("users", [])
    user = next((u for u in users if str(u.get("loginId", "")).strip().lower() == login_id), None)
    if not user:
        return jsonify({"error": "No member found with that User ID."}), 404

    saved_mobile = clean_phone(user.get("mobile", ""))
    if not saved_mobile:
        return jsonify({"error": "No mobile number saved on this account. Ask Admin to add it."}), 400

    if str(user.get("name", "")).strip().lower() != name or saved_mobile[-10:] != mobile[-10:]:
        return jsonify({"error": "Name or Mobile Number does not match our records."}), 400

    otp_code = str(secrets.randbelow(900000) + 100000)
    expires_at = int(time.time()) + OTP_TTL_SECONDS
    now_str = now_ist().strftime("%H:%M:%S")

    with get_conn() as conn:
        conn.execute(
            "INSERT OR REPLACE INTO otps (login_id, name, mobile, code, expires_at, created_at) VALUES (?, ?, ?, ?, ?, ?)",
            (login_id, user.get("name", ""), saved_mobile[-10:], otp_code, expires_at, now_str),
        )
        conn.commit()

    # Auto-send OTP ONLY to the user's private Telegram chat (never to a group)
    tg_sent = False
    tg_err = ""
    token, _ = _get_telegram_config()
    target_chat = str(user.get("telegramChatId", "")).strip()
    if not _is_private_chat_id(target_chat):
        found_cid = get_tg_link(login_id) or (_lookup_private_chat_id(token, login_id) if token else "")
        if found_cid:
            target_chat = found_cid
            user["telegramChatId"] = found_cid
            save_tg_link(login_id, found_cid)
            save_doc("ppc/state", data)
    if token and _is_private_chat_id(target_chat):
        msg = (
            f"Triveni Almirah PPC — Private Password Reset OTP\n\n"
            f"Member: {user.get('name', '')} ({login_id})\n"
            f"OTP: {otp_code}\n"
            f"Valid for 10 minutes. Do not share this code."
        )
        _send_telegram_async(token, target_chat, msg)
        tg_sent = True
    elif not _is_private_chat_id(target_chat):
        tg_err = "Private Telegram chat not linked. Open @TriveniUnit5Bot and tap Start first."

    return jsonify({
        "ok": True,
        "expiresInSec": OTP_TTL_SECONDS,
        "telegramSent": tg_sent,
        "telegramError": tg_err
    })


@app.route("/api/otp/pending", methods=["GET"])
def api_otp_pending():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _user_has_perm(data, actor, "approveMembers"):
        return jsonify({"error": "Permission denied."}), 403
    now_ts = int(time.time())
    with get_conn() as conn:
        conn.execute("DELETE FROM otps WHERE expires_at <= ?", (now_ts,))
        rows = conn.execute(
            "SELECT login_id, name, mobile, code, expires_at, created_at FROM otps ORDER BY expires_at DESC"
        ).fetchall()
        conn.commit()
    items = [
        {
            "loginId": r[0],
            "name": r[1],
            "mobile": r[2],
            "code": r[3],
            "expiresInSec": max(0, r[4] - now_ts),
            "createdAt": r[5],
        }
        for r in rows
    ]
    return jsonify({"otps": items})


@app.route("/api/otp/verify", methods=["POST"])
def api_otp_verify():
    body = request.get_json(silent=True) or {}
    login_id = str(body.get("loginId", "")).strip().lower()
    otp = str(body.get("otp", "")).strip()
    new_pin = str(body.get("newPin", "")).strip()

    if not login_id or len(otp) != 6 or len(new_pin) < 4:
        return jsonify({"error": "Enter User ID, 6-digit OTP, and 4+ char new password."}), 400

    now_ts = int(time.time())
    with get_conn() as conn:
        row = conn.execute(
            "SELECT code, expires_at FROM otps WHERE login_id = ?", (login_id,)
        ).fetchone()
        if not row:
            return jsonify({"error": "No active OTP found. Request a new OTP."}), 400
        if now_ts > row[1]:
            conn.execute("DELETE FROM otps WHERE login_id = ?", (login_id,))
            conn.commit()
            return jsonify({"error": "OTP expired. Please request a new OTP."}), 400
        if row[0] != otp:
            return jsonify({"error": "Incorrect OTP. Please check Telegram and try again."}), 400
        conn.execute("DELETE FROM otps WHERE login_id = ?", (login_id,))
        conn.commit()

    data, _, _ = get_or_init_state()
    updated = False
    for u in data["users"]:
        if str(u.get("loginId", "")).strip().lower() == login_id:
            _set_user_pin(u, new_pin)
            updated = True
            break

    if not updated:
        return jsonify({"error": "User not found."}), 404

    audit = data.get("audit", [])
    audit.insert(0, {
        "id": f"otp_{now_ts}",
        "at": now_ist().strftime("%d/%m/%Y, %I:%M:%S %p"),
        "by": f"{login_id} (Telegram OTP)",
        "action": "Password Reset (OTP)",
        "shop": "Account",
        "ref": login_id,
        "detail": "Password reset via 6-digit Telegram OTP"
    })
    data["audit"] = audit[:350]
    save_doc("ppc/state", data)
    return jsonify({"ok": True})


# ---------------- TELEGRAM BOT & WEBHOOK ----------------

def _get_telegram_config():
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    default_chat = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    data, _, _ = get_doc("ppc/state")
    if isinstance(data, dict) and isinstance(data.get("telegram"), dict):
        tg = data["telegram"]
        if not token:
            token = str(tg.get("botToken", "")).strip()
        if not default_chat:
            default_chat = str(tg.get("defaultChatId", "")).strip()
    return token, default_chat


def _send_telegram_message(token, chat_id, text, timeout=6):
    url = f"https://api.telegram.org/bot{token}/sendMessage"
    data = {"chat_id": str(chat_id).strip(), "text": text}
    if _TG_SESSION is not None:
        try:
            resp = _TG_SESSION.post(url, json=data, timeout=timeout)
            try:
                body = resp.json()
            except Exception:
                body = {}
            if resp.ok and body.get("ok"):
                return True, None
            return False, body.get("description") or f"HTTP {resp.status_code}"
        except Exception as e:
            return False, str(e)
    payload = json.dumps(data).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=payload,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = json.loads(resp.read().decode("utf-8"))
            if body.get("ok"):
                return True, None
            return False, body.get("description", "Telegram API error")
    except urllib.error.HTTPError as e:
        try:
            err_body = json.loads(e.read().decode("utf-8"))
            return False, err_body.get("description", f"HTTP {e.code}")
        except Exception:
            return False, f"HTTP {e.code}"
    except Exception as e:
        return False, str(e)


def _is_private_chat_id(chat_id):
    s = str(chat_id or "").strip()
    return bool(re.fullmatch(r"[1-9][0-9]{4,19}", s))


def _lookup_private_chat_id(token, login_id):
    if not token or not login_id:
        return ""
    lid = str(login_id).strip().lower()
    url = f"https://api.telegram.org/bot{token}/getUpdates?limit=50"
    try:
        if _TG_SESSION is not None:
            resp = _TG_SESSION.get(url, timeout=5)
            body = resp.json() if resp.ok else {}
        else:
            with urllib.request.urlopen(url, timeout=5) as resp:
                body = json.loads(resp.read().decode("utf-8"))
        if not body.get("ok"):
            return ""
        for upd in reversed(body.get("result", [])):
            msg = upd.get("message") or {}
            chat = msg.get("chat") or {}
            if chat.get("type") != "private":
                continue
            txt = str(msg.get("text", "")).strip().lower()
            if txt == f"/start {lid}" or txt == lid:
                cid = str(chat.get("id", "")).strip()
                if _is_private_chat_id(cid):
                    return cid
    except Exception:
        pass
    return ""


def _send_telegram_async(token, chat_id, text):
    def _worker():
        _send_telegram_message(token, chat_id, text, timeout=8)
    threading.Thread(target=_worker, daemon=True).start()


def _tg_group_icon(category):
    return {
        "app_update": "🚀",
        "report": "📝",
        "verify": "✅",
        "lot": "📋",
        "target": "🎯",
        "member": "👤",
        "member_reg": "👤",
        "update": "🔔",
    }.get(str(category or "update").lower(), "🔔")


def _format_group_msg(title, detail="", actor_name="", category="update"):
    icon = _tg_group_icon(category)
    now_lbl = now_ist().strftime("%d/%m/%Y, %I:%M %p IST")
    parts = [f"{icon} Triveni PPC — {str(title or 'Update').strip()}"]
    det = str(detail or "").strip()
    if det:
        parts.append(det)
    by = str(actor_name or "").strip()
    parts.append(f"By: {by} · {now_lbl}" if by else now_lbl)
    return "\n".join(parts)


def _notify_group_async(data, title, detail="", actor_name="", category="update", force=False):
    tg_cfg = data.get("telegram") if isinstance(data, dict) and isinstance(data.get("telegram"), dict) else {}
    if not force and tg_cfg.get("autoGroupUpdates", True) is False:
        return False, "Auto group updates disabled."
    token, default_chat = _get_telegram_config()
    if not token or not default_chat:
        return False, "Telegram bot token or group chat ID not configured."
    msg = _format_group_msg(title, detail, actor_name, category)
    _send_telegram_async(token, default_chat, msg)
    return True, None


TG_DEPLOY_META_PATH = "system/tg_auto"


def _claim_tg_auto_slot(deploy_id, on_startup=False):
    """Cross-worker atomic claim via SQLite BEGIN IMMEDIATE.
    Returns ('code_update' | 'reload' | None).
    - 'code_update': code files changed (or retry after failed push).
    - 'reload': server reloaded on PythonAnywhere with unchanged code (deduped across workers for 45s).
    """
    now_ts = time.time()
    now_str = now_ist().isoformat(timespec="seconds")
    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute("SELECT data, version FROM docs WHERE path = ?", (TG_DEPLOY_META_PATH,)).fetchone()
        meta = json.loads(row[0]) if row else {}
        ver = (row[1] + 1) if row else 1

        last_tg_deploy = str(meta.get("lastTgDeployId", "") or "")
        last_claim_ts = float(meta.get("lastClaimTs", 0) or 0)
        last_reload_ts = float(meta.get("lastReloadTs", 0) or 0)
        last_reload_claim_ts = float(meta.get("lastReloadClaimTs", 0) or 0)

        kind = None
        if last_tg_deploy != deploy_id:
            cooldown = 15.0 if on_startup else 60.0
            if (now_ts - last_claim_ts) >= cooldown:
                kind = "code_update"
                meta["lastClaimTs"] = now_ts
        elif on_startup:
            if (now_ts - last_reload_ts) >= 45.0 and (now_ts - last_reload_claim_ts) >= 45.0:
                kind = "reload"
                meta["lastReloadClaimTs"] = now_ts

        if kind:
            conn.execute(
                "INSERT OR REPLACE INTO docs (path, data, version, updated_at) VALUES (?, ?, ?, ?)",
                (TG_DEPLOY_META_PATH, json.dumps(meta, separators=(",", ":")), ver, now_str),
            )
        conn.commit()
    return kind


def _mark_tg_auto_sent(deploy_id, kind):
    now_ts = time.time()
    now_str = now_ist().isoformat(timespec="seconds")
    with get_conn() as conn:
        conn.execute("BEGIN IMMEDIATE")
        row = conn.execute("SELECT data, version FROM docs WHERE path = ?", (TG_DEPLOY_META_PATH,)).fetchone()
        meta = json.loads(row[0]) if row else {}
        ver = (row[1] + 1) if row else 1
        meta["lastTgDeployId"] = deploy_id
        meta["lastTgSentAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
        meta["lastReloadTs"] = now_ts
        meta["lastKind"] = kind
        conn.execute(
            "INSERT OR REPLACE INTO docs (path, data, version, updated_at) VALUES (?, ?, ?, ?)",
            (TG_DEPLOY_META_PATH, json.dumps(meta, separators=(",", ":")), ver, now_str),
        )
        conn.commit()


def _ensure_app_update_announced(data, ver, upd, on_startup=False):
    global _last_tg_auto_attempt
    deploy_id = _get_deploy_id()
    with _app_update_lock:
        fresh, fresh_v, fresh_u = get_doc("ppc/state")
        if isinstance(fresh, dict):
            data, ver, upd = fresh, fresh_v, fresh_u
        changed = False

        if data.get("lastAnnouncedVersion") != deploy_id:
            data["lastAnnouncedVersion"] = deploy_id
            data["lastAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
            notif = {
                "id": f"appupd_{int(time.time()*1000)}",
                "type": "app_update",
                "title": APP_UPDATE_TITLE,
                "detail": f"v{APP_VERSION}\n{APP_UPDATE_NOTES}",
                "roles": None,
                "by": "System Update",
                "byId": "",
                "at": now_ist().strftime("%I:%M %p"),
                "date": now_ist().strftime("%Y-%m-%d"),
                "readBy": [],
            }
            notifs = data.get("notifications") if isinstance(data.get("notifications"), list) else []
            notifs.insert(0, notif)
            data["notifications"] = notifs[:80]
            changed = True

        tg_cfg = data.get("telegram") if isinstance(data.get("telegram"), dict) else {}
        if tg_cfg.get("autoGroupUpdates", True) is not False:
            token, default_chat = _get_telegram_config()
            if token and default_chat:
                kind = _claim_tg_auto_slot(deploy_id, on_startup=on_startup)
                if kind == "code_update":
                    _last_tg_auto_attempt = time.time()
                    msg = _format_group_msg(
                        APP_UPDATE_TITLE,
                        f"Version: {APP_VERSION}\n\n{APP_UPDATE_NOTES}",
                        "System Update",
                        "app_update",
                    )
                    ok, err = _send_telegram_message(token, default_chat, msg, timeout=8)
                    if ok:
                        _mark_tg_auto_sent(deploy_id, kind)
                        data["lastTgAnnouncedVersion"] = deploy_id
                        data["lastTgAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
                        changed = True
                        print(f"[AutoUpdate] Telegram group code-update push sent for {deploy_id}", flush=True)
                    else:
                        print(f"[AutoUpdate] Telegram group code-update push FAILED for {deploy_id}: {err}", flush=True)
                elif kind == "reload":
                    _last_tg_auto_attempt = time.time()
                    msg = _format_group_msg(
                        "App Reloaded & Live",
                        f"Web app refreshed and reloaded on server.\nVersion: {APP_VERSION}",
                        "Server Reload",
                        "app_update",
                    )
                    ok, err = _send_telegram_message(token, default_chat, msg, timeout=8)
                    if ok:
                        _mark_tg_auto_sent(deploy_id, kind)
                        data["lastTgAnnouncedVersion"] = deploy_id
                        data["lastTgAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
                        changed = True
                        print(f"[AutoUpdate] Telegram group reload push sent for {deploy_id}", flush=True)
                    else:
                        print(f"[AutoUpdate] Telegram group reload push FAILED for {deploy_id}: {err}", flush=True)
            else:
                if time.time() - _last_tg_auto_attempt >= 300:
                    _last_tg_auto_attempt = time.time()
                    print("[AutoUpdate] Skipped Telegram push: bot token or group chat ID missing", flush=True)

        if changed:
            ver, upd = save_doc("ppc/state", data)
    return data, ver, upd


def _maybe_auto_announce_update(on_startup=False):
    try:
        data, ver, upd = get_doc("ppc/state")
        if not isinstance(data, dict):
            return
        deploy_id = _get_deploy_id()
        if on_startup or data.get("lastAnnouncedVersion") != deploy_id or data.get("lastTgAnnouncedVersion") != deploy_id:
            _ensure_app_update_announced(data, ver, upd, on_startup=on_startup)
    except Exception as e:
        print(f"[AutoUpdate] Error: {e}", flush=True)


def _tg_check_rate_limit(user_id):
    now = time.time()
    key = str(user_id or "anon")
    with _tg_notify_lock:
        recent = [t for t in _tg_notify_reqs.get(key, []) if now - t < 60.0]
        if len(recent) >= 24:
            _tg_notify_reqs[key] = recent
            return False
        recent.append(now)
        _tg_notify_reqs[key] = recent
        return True


@app.route("/api/telegram/webhook", methods=["POST"])
def api_telegram_webhook():
    """Instant Telegram Webhook: links a member's private chat_id as soon as they tap Start."""
    upd = request.get_json(silent=True) or {}
    msg = upd.get("message") or {}
    chat = msg.get("chat") or {}
    if chat.get("type") != "private":
        return jsonify({"ok": True})
    cid = str(chat.get("id", "")).strip()
    txt = str(msg.get("text", "")).strip()
    if not _is_private_chat_id(cid) or not txt:
        return jsonify({"ok": True})

    token, _ = _get_telegram_config()
    low = txt.lower().strip()
    lid = ""
    if low.startswith("/start "):
        lid = low.split(" ", 1)[1].strip()
    elif not low.startswith("/"):
        lid = low

    if lid:
        save_tg_link(lid, cid)
        data, _, _ = get_or_init_state()
        matched_user = None
        for u in data.get("users", []):
            if str(u.get("loginId", "")).strip().lower() == lid:
                u["telegramChatId"] = cid
                matched_user = u
                save_doc("ppc/state", data)
                break
        if token:
            if matched_user:
                _send_telegram_async(
                    token,
                    cid,
                    f"✅ Linked! Hello {matched_user.get('name', lid)}, you will receive approvals & OTPs here.",
                )
            else:
                _send_telegram_async(
                    token,
                    cid,
                    f"✅ Chat linked for User ID '{lid}'. Now submit your registration in the app to receive your approval message here.",
                )
        return jsonify({"ok": True, "linked": lid})

    if token and low == "/start":
        _send_telegram_async(
            token,
            cid,
            "Welcome to Triveni Almirah PPC Bot! Reply with your exact App User ID (e.g. rahul01) to link your private chat for approvals & OTPs.",
        )
    return jsonify({"ok": True})


@app.route("/api/telegram/set-webhook", methods=["POST"])
def api_telegram_set_webhook():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can configure Telegram Webhook."}), 403
    body = request.get_json(silent=True) or {}
    token = str(body.get("botToken", "")).strip()
    if not token:
        token, _ = _get_telegram_config()
    if not token:
        return jsonify({"error": "Save Bot Token first."}), 400
    host = request.host_url.rstrip("/")
    if host.startswith("http://"):
        host = "https://" + host[len("http://"):]
    webhook_url = f"{host}/api/telegram/webhook"
    url = f"https://api.telegram.org/bot{token}/setWebhook"
    try:
        if _TG_SESSION is not None:
            resp = _TG_SESSION.post(url, json={"url": webhook_url}, timeout=8)
            res = resp.json() if resp.ok else {"ok": False, "description": f"HTTP {resp.status_code}"}
        else:
            req = urllib.request.Request(
                url,
                data=json.dumps({"url": webhook_url}).encode("utf-8"),
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req, timeout=8) as r:
                res = json.loads(r.read().decode("utf-8"))
        if res.get("ok"):
            return jsonify({"ok": True, "webhookUrl": webhook_url})
        return jsonify({"error": res.get("description", "Failed to set webhook.")}), 502
    except Exception as e:
        return jsonify({"error": str(e)}), 502


@app.route("/api/telegram/send", methods=["POST"])
def api_telegram_send():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or not _user_has_perm(data, actor, "approveMembers"):
        return jsonify({"error": "Permission denied."}), 403

    body = request.get_json(silent=True) or {}
    text = str(body.get("text", "")).strip()
    private_only = bool(body.get("privateOnly", False))
    login_id = str(body.get("loginId", "")).strip().lower()
    if not text:
        return jsonify({"error": "Message text is required."}), 400
    token, default_chat = _get_telegram_config()
    if not token:
        return jsonify({"error": "Telegram Bot Token not configured in Admin Control."}), 400
    chat_id = str(body.get("chatId", "")).strip()
    if private_only:
        if not _is_private_chat_id(chat_id) and login_id:
            found_cid = get_tg_link(login_id) or _lookup_private_chat_id(token, login_id)
            if found_cid:
                chat_id = found_cid
                save_tg_link(login_id, found_cid)
                for u in data.get("users", []):
                    if str(u.get("loginId", "")).strip().lower() == login_id:
                        u["telegramChatId"] = found_cid
                        save_doc("ppc/state", data)
                        break
        if not _is_private_chat_id(chat_id):
            return jsonify({"error": "Member has not linked their private Telegram chat yet. Ask them to open @TriveniUnit5Bot and tap Start."}), 400
    else:
        chat_id = chat_id or default_chat
        if not chat_id:
            return jsonify({"error": "No Telegram Chat ID provided."}), 400
    _send_telegram_async(token, chat_id, text)
    return jsonify({"ok": True, "queued": True, "chatId": chat_id})


@app.route("/api/telegram/test", methods=["POST"])
def api_telegram_test():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can test Telegram Bot."}), 403

    body = request.get_json(silent=True) or {}
    token = str(body.get("botToken", "")).strip()
    chat_id = str(body.get("chatId", "")).strip()
    if not token or not chat_id:
        cfg_token, cfg_chat = _get_telegram_config()
        token = token or cfg_token
        chat_id = chat_id or cfg_chat
    if not token or not chat_id:
        return jsonify({"error": "Enter both Bot Token and Chat ID to test."}), 400
    ok, err = _send_telegram_message(
        token,
        chat_id,
        "Triveni Almirah PPC — Telegram Bot is connected and working!"
    )
    if not ok:
        return jsonify({"error": err or "Telegram test failed."}), 502
    return jsonify({"ok": True})


@app.route("/api/telegram/notify-group", methods=["POST"])
def api_telegram_notify_group():
    # Automatic Telegram Group pushes are restricted strictly to code changes and PythonAnywhere reloads.
    return jsonify({
        "ok": True,
        "sent": False,
        "reason": "In-app permission, setting, and report changes do not auto-push to the Telegram Group."
    })


@app.route("/api/telegram/broadcast", methods=["POST"])
def api_telegram_broadcast():
    data, _, _ = get_or_init_state()
    actor = _get_current_user(data)
    if not actor or actor.get("role") != "admin":
        return jsonify({"error": "Only Admin can broadcast app updates."}), 403
    body = request.get_json(silent=True) or {}
    title = str(body.get("title", "")).strip()[:120] or APP_UPDATE_TITLE
    detail = str(body.get("detail", "")).strip()[:900] or f"v{APP_VERSION}\n{APP_UPDATE_NOTES}"
    mark_ver = bool(body.get("markCurrentVersion", False))
    by_name = actor.get("name", "Admin")

    notifs = data.get("notifications") if isinstance(data.get("notifications"), list) else []
    notifs.insert(0, {
        "id": f"bcast_{int(time.time()*1000)}",
        "type": "app_update",
        "title": title,
        "detail": detail,
        "roles": None,
        "by": by_name,
        "byId": "",
        "at": now_ist().strftime("%I:%M %p"),
        "date": now_ist().strftime("%Y-%m-%d"),
        "readBy": [],
    })
    data["notifications"] = notifs[:80]
    deploy_id = _get_deploy_id()
    if mark_ver:
        data["lastAnnouncedVersion"] = deploy_id
        data["lastAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")

    token, default_chat = _get_telegram_config()
    tg_sent = False
    tg_err = ""
    if token and default_chat:
        msg = _format_group_msg(title, detail, by_name, "app_update")
        tg_sent, err = _send_telegram_message(token, default_chat, msg, timeout=8)
        if tg_sent and mark_ver:
            _mark_tg_auto_sent(deploy_id, "manual_broadcast")
            data["lastTgAnnouncedVersion"] = deploy_id
            data["lastTgAnnouncedAt"] = now_ist().strftime("%d/%m/%Y, %I:%M %p")
        elif not tg_sent:
            tg_err = err or "Telegram send failed."
    else:
        tg_err = "Bot Token or Plant Group Chat ID is not configured."

    new_v, _ = save_doc("ppc/state", data)

    return jsonify({"ok": True, "v": new_v, "telegramSent": tg_sent, "telegramError": tg_err})



def is_module_enabled(module_key):
    key = str(module_key or "").strip()
    if not key:
        return False
    with get_conn() as conn:
        row = conn.execute(
            "SELECT is_enabled FROM module_settings WHERE module_key = ?", (key,)
        ).fetchone()
    return bool(row and int(row[0]) == 1)


def require_module(module_key):
    """Reusable Flask route guard: blocks access with HTTP 403 when Admin disables a module."""
    def decorator(fn):
        @wraps(fn)
        def wrapper(*args, **kwargs):
            if not is_module_enabled(module_key):
                return jsonify({"error": "Module disabled by Admin"}), 403
            return fn(*args, **kwargs)
        return wrapper
    return decorator


# === VANI HYBRID AI (GOOGLE AI STUDIO / GEMINI FREE TIER: AUDIO STT + CHAT + FEEDBACK) ===
def _get_gemini_api_key(data=None):
    env_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if env_key:
        return env_key, "env"
    if data is None:
        data, _, _ = get_doc("ppc/state")
    if isinstance(data, dict) and isinstance(data.get("ai"), dict):
        saved = str(data["ai"].get("geminiApiKey", "")).strip()
        if saved:
            return saved, "admin"
    return "", ""


def _ai_check_rate_limit(user_id):
    now = time.time()
    key = str(user_id or "anon")
    with _ai_rate_lock:
        recent = [t for t in _ai_user_reqs.get(key, []) if now - t < 60.0]
        if len(recent) >= AI_RATE_LIMIT_PER_MIN:
            _ai_user_reqs[key] = recent
            return False
        recent.append(now)
        _ai_user_reqs[key] = recent
        return True


def _ai_whole(v):
    try:
        n = float(v)
        if n != n:
            return 0
        return max(0, int(round(n)))
    except Exception:
        return 0


def _ai_norm_model(m):
    return str(m or "").strip().upper()


def _ai_tab_allowed(data, actor, tab_key):
    if not tab_key or tab_key not in AI_VALID_TABS:
        return None
    mod_k = AI_TAB_MODULE_MAP.get(tab_key)
    if mod_k and not is_module_enabled(mod_k):
        return "home"
    if tab_key == "admin" and actor.get("role") != "admin":
        return "home"
    if tab_key == "members" and not (
        _user_has_perm(data, actor, "viewMembers")
        or _user_has_perm(data, actor, "approveMembers")
        or _user_has_perm(data, actor, "modifyMembers")
    ):
        return "home"
    if tab_key == "reports" and not _user_has_perm(data, actor, "viewReports"):
        return "home"
    return tab_key


def _build_ai_plant_context(data, actor):
    """Build a compact, module-aware, role-gated, PII-free Inside-Plant Operations snapshot for Vani."""
    now_dt = now_ist()
    today = now_dt.strftime("%Y-%m-%d")
    features = data.get("features") if isinstance(data.get("features"), dict) else {}
    must_ver = bool(features.get("requireVerifiedForDownstream", False))
    use_buf = bool(features.get("enableBufferOpeningStock", True))

    flags, _ = get_active_modules_map()
    enabled_mods = [k for k, v in flags.items() if v]
    disabled_mods = [k for k, v in flags.items() if not v]

    actor_role = str(actor.get("role") or "supervisor").strip().lower()
    actor_uid = str(actor.get("id") or "").strip()
    actor_name = str(actor.get("name") or "Staff").strip()
    actor_dept = _staff_department_label(actor)
    is_mgr_or_admin = _is_admin_or_manager_role(data, actor)

    # ---- 1. PRODUCTION (ALWAYS ACTIVE) ----
    lots = [l for l in (data.get("lots") or []) if isinstance(l, dict) and not l.get("archived")]
    subs = [s for s in (data.get("submissions") or []) if isinstance(s, dict) and not s.get("reverted")]
    targets = [t for t in (data.get("targets") or []) if isinstance(t, dict)]
    buf_map = data.get("bufferStock") if isinstance(data.get("bufferStock"), dict) else {}

    def shop_lot_tot(shop_k, lot_id, only_ver=False):
        b = d = 0
        for s in subs:
            if s.get("shop") != shop_k or s.get("lotId") != lot_id:
                continue
            if only_ver and not s.get("verified"):
                continue
            b += _ai_whole(s.get("bodyQty"))
            d += _ai_whole(s.get("doorQty"))
        return b, d

    def shop_model_tot(shop_k, model_n=None, only_ver=False):
        b = d = 0
        for s in subs:
            if s.get("shop") != shop_k:
                continue
            if only_ver and not s.get("verified"):
                continue
            if model_n and _ai_norm_model(s.get("model")) != model_n:
                continue
            b += _ai_whole(s.get("bodyQty"))
            d += _ai_whole(s.get("doorQty"))
        return b, d

    def downstream_avail(shop_k, model_n=None):
        prev_k = "mc" if shop_k == "fab" else ("fab" if shop_k == "nc" else "nc")
        up_b, up_d = shop_model_tot(prev_k, model_n, must_ver)
        bf_b = bf_d = 0
        if use_buf:
            lot_by_id = {l.get("id"): l for l in (data.get("lots") or []) if isinstance(l, dict)}
            for k, v in buf_map.items():
                if not isinstance(v, dict)
