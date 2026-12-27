import os
import json
import sqlite3
import shutil
from datetime import datetime
from flask import Flask, request, jsonify, send_from_directory, Response

app = Flask(__name__)

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.environ.get("DB_PATH", os.path.join(BASE_DIR, "triveni_ppc.db"))
BACKUP_DIR = os.path.join(BASE_DIR, "backups")
ALLOWED_PATHS = {"ppc/state", "ppc_v8/state", "ppc_v7/state", "ppc_v6/state", "allshops/state"}
MAX_BACKUPS = 14

_last_backup_date = None


def get_conn():
    return sqlite3.connect(DB_PATH, timeout=15)


def init_db():
    os.makedirs(BACKUP_DIR, exist_ok=True)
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
        conn.commit()


def create_daily_backup():
    global _last_backup_date
    today = datetime.now().strftime("%Y-%m-%d")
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


def get_version(path="ppc/state"):
    with get_conn() as conn:
        row = conn.execute("SELECT version FROM docs WHERE path = ?", (path,)).fetchone()
        return row[0] if row else 0


def save_doc(path, payload):
    now_str = datetime.now().isoformat(timespec="seconds")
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


@app.after_request
def add_headers(response):
    if request.path.startswith("/api/"):
        response.headers["Cache-Control"] = "no-store, no-cache, must-revalidate, max-age=0"
    return response


@app.route("/")
def index():
    return send_from_directory(BASE_DIR, "index.html")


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


@app.route("/api/data", methods=["GET"])
def api_data():
    client_v = request.args.get("v", -1, type=int)
    current_v = get_version("ppc/state")
    if current_v == 0:
        return jsonify({"v": 0, "docs": {}})
    if client_v == current_v:
        return jsonify({"v": current_v})
    data, current_v, _ = get_doc("ppc/state")
    return jsonify({"v": current_v, "docs": {"ppc/state": data}})


@app.route("/api/doc", methods=["PUT"])
def api_doc():
    path = request.args.get("path", "ppc/state").strip()
    if path not in ALLOWED_PATHS:
        return jsonify({"error": "Invalid document path"}), 400
    payload = request.get_json(silent=True)
    if not isinstance(payload, dict):
        return jsonify({"error": "Invalid JSON payload"}), 400
    new_ver, updated_at = save_doc("ppc/state", payload)
    return jsonify({"v": new_ver, "updated_at": updated_at, "ok": True})


@app.route("/api/backup", methods=["GET"])
def api_backup():
    data, current_v, _ = get_doc("ppc/state")
    if data is None:
        return jsonify({"error": "No data yet"}), 404
    today = datetime.now().strftime("%Y-%m-%d")
    return Response(
        json.dumps(data, indent=2),
        mimetype="application/json",
        headers={"Content-Disposition": f"attachment; filename=triveni-ppc-backup-{today}-v{current_v}.json"},
    )


init_db()

if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5000))
    app.run(host="0.0.0.0", port=port)
