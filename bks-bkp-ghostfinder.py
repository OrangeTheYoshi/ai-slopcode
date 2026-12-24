#!/usr/bin/env python3
"""Find and download Chadsoft best-known lap and cumulative-pace ghosts."""

import csv
import io
import json
import os
import queue
import re
import tempfile
import threading
import tkinter as tk
from datetime import datetime, timezone
from decimal import Decimal, InvalidOperation
from pathlib import Path
from tkinter import filedialog, messagebox, ttk
from urllib.parse import urlencode, urljoin, urlsplit
from urllib.request import Request, urlopen

ROOT = "https://tt.chadsoft.co.uk/"
HOST = "tt.chadsoft.co.uk"
SHEET_URL = "https://docs.google.com/spreadsheets/d/1wZTtdNr7eSLoaQN259HjTaX1SivPcaJy9vgYvT2zYyY/export?format=csv&gid="
PAGE_SIZE = 100
CACHE_DIR = Path(os.environ.get("LOCALAPPDATA") or Path.home() / ".cache") / "BKS-BKP-GhostFinder"
CACHE_VERSION = 2
CATEGORIES = {0: "Normal", 1: "Glitch", 2: "No-shortcut", 3: "TAS",
              4: "Normal", 5: "Glitch", 6: "No-shortcut", 7: "TAS",
              16: "Shortcut", 20: "Shortcut"}
# Internal course slot IDs in the order shown across the eight in-game cups.
COURSE_ORDER = (
    8, 1, 2, 4,       # Mushroom Cup
    0, 5, 6, 7,       # Flower Cup
    9, 15, 11, 3,     # Star Cup
    14, 10, 12, 13,   # Special Cup
    16, 20, 25, 26,   # Shell Cup
    27, 31, 23, 18,   # Banana Cup
    21, 30, 29, 17,   # Leaf Cup
    24, 22, 19, 28,   # Lightning Cup
)
COURSE_RANK = {slot: rank for rank, slot in enumerate(COURSE_ORDER)}


def checked_url(link, suffix=None):
    if not isinstance(link, str):
        raise ValueError("Missing Chadsoft link")
    url = urljoin(ROOT, link)
    parts = urlsplit(url)
    if parts.scheme != "https" or parts.hostname != HOST or parts.username or parts.password:
        raise ValueError("Unexpected Chadsoft URL")
    if suffix and not parts.path.endswith(suffix):
        raise ValueError("Unexpected file type")
    return url


def get_bytes(url):
    request = Request(checked_url(url), headers={
        "User-Agent": "BKS-BKP-GhostFinder/1.0", "Accept": "application/json, application/octet-stream"})
    with urlopen(request, timeout=60) as response:
        checked_url(response.geturl())
        return response.read()


def get_json(url):
    return json.loads(get_bytes(url))


def parse_time(value):
    """Return exact seconds; Chadsoft times can have 12 fractional digits."""
    if not isinstance(value, str):
        return None
    match = re.fullmatch(r"(?:(\d+):)?(\d{1,2})\.(\d+)", value.strip())
    if not match or (match[1] is not None and int(match[2]) >= 60):
        return None
    try:
        return Decimal(int(match[1] or 0) * 60 + int(match[2])) + Decimal("0." + match[3])
    except InvalidOperation:
        return None


def display_time(value):
    minutes = int(value // 60)
    seconds = value - minutes * 60
    return f"{minutes}:{seconds:015.12f}".rstrip("0").rstrip(".")


def load_sheet_rows(gid):
    request = Request(SHEET_URL + str(gid), headers={"User-Agent": "Mozilla/5.0", "Accept": "text/csv"})
    with urlopen(request, timeout=60) as response:
        parts = urlsplit(response.geturl())
        if parts.scheme != "https" or not (parts.hostname == "docs.google.com" or
                                            (parts.hostname or "").endswith(".googleusercontent.com")):
            raise ValueError("Unexpected spreadsheet export URL")
        return list(csv.reader(io.StringIO(response.read().decode("utf-8-sig"))))


def normalized_track(name):
    name = name.strip().rstrip("*").strip().casefold()
    return "dk summit" if name == "dk's snowboard cross" else name


def sheet_category_matches(label, category_id):
    label = label.casefold()
    if label.startswith("no shortcut"):
        return category_id in (0, 2)
    if label.startswith("shortcut"):
        return category_id in (0, 16)
    if label.startswith("no glitch"):
        return category_id in (0, 2, 16)
    if label.startswith("glitch"):
        return category_id == 1
    return category_id == 0


def chadsoft_ghost_url(value):
    """Convert only recognizable Chadsoft ghost links to the API host."""
    parts = urlsplit(value.strip())
    if parts.scheme != "https" or parts.hostname not in ("chadsoft.co.uk", "www.chadsoft.co.uk", HOST):
        return None
    match = re.fullmatch(r"/(?:time-trials/)?rkgd/([0-9A-Fa-f]{2})/([0-9A-Fa-f]{2})/([0-9A-Fa-f]{36})\.(?:html|json|rkg)", parts.path)
    if not match:
        return None
    return ROOT + "rkgd/" + "/".join(match.groups()) + ".json"


def parse_sheet_records(rows, kind):
    records = []
    for i, original in enumerate(rows):
        row = original + [""] * max(0, 14 - len(original))
        if kind == "BKS":
            if row[1].strip().startswith("Pseudo BKS"):
                break
            if row[9].strip() != "Total:" or i + 1 >= len(rows):
                continue
            values = rows[i + 1] + [""] * 14
            times = [parse_time(values[col]) for col in (4, 6, 8)]
            if any(t is None or t <= 0 for t in times):
                continue
            next_row = (rows[i + 2] if i + 2 < len(rows) else []) + [""] * 14
            links = [[url for url in (chadsoft_ghost_url(next_row[col - 1]), chadsoft_ghost_url(next_row[col])) if url]
                     for col in (4, 6, 8)]
            records.append({"track": normalized_track(row[1]), "category": values[1].strip() or "Normal",
                            "vehicle": row[2].strip(), "strategy": values[2].strip(),
                            "players": [row[col].strip() for col in (4, 6, 8)], "times": times, "links": links})
        elif kind == "BKP" and row[4:6] == ["Lap 1", "Lap 2"] and i + 1 < len(rows):
            values = rows[i + 1] + [""] * 14
            times = [parse_time(values[4]), parse_time(values[5])]
            if any(t is None or t <= 0 for t in times):
                continue
            before = (rows[i - 1] if i else []) + [""] * 14
            after = (rows[i + 2] if i + 2 < len(rows) else []) + [""] * 14
            links = [url for url in (chadsoft_ghost_url(row[7]),
                                     *(chadsoft_ghost_url(v) for v in after)) if url]
            records.append({"track": normalized_track(row[1]), "category": values[1].strip() or "Normal",
                            "vehicle": row[3].strip(), "strategy": values[3].strip(),
                            "players": [before[3].strip()], "times": times, "links": [links]})
    return records


def sort_tracks(tracks):
    def key(track):
        # Cached and newly fetched tracks both carry the slot in this URL.
        url = track["categories"][0]["url"]
        match = re.match(r"^/leaderboard/([0-9A-Fa-f]{2})/", urlsplit(url).path)
        rank = COURSE_RANK.get(int(match[1], 16), len(COURSE_ORDER)) if match else len(COURSE_ORDER)
        return rank, track["name"].casefold(), track.get("version", ""), track["id"]
    return sorted(tracks, key=key)


def index_tracks(data):
    """Group Nintendo track leaderboards by slot and track ID."""
    tracks = {}
    for item in data.get("leaderboards", []):
        if item.get("defaultTrack") is not True:
            continue
        link = item.get("_links", {}).get("item", {}).get("href")
        match = re.fullmatch(r"/leaderboard/([0-9A-Fa-f]{2})/([0-9A-Fa-f]{40})/([0-9A-Fa-f]{2})\.json", link or "")
        if not match:
            continue
        slot, track_id, path_category = match.groups()
        key = (slot, track_id)
        track = tracks.setdefault(key, {"name": item.get("name") or f"Unknown track {track_id}",
                                        "id": track_id, "categories": []})
        if item.get("name"):
            track["name"] = item["name"]
        version = item.get("version") or item.get("trackVersion")
        if version:
            track["version"] = str(version)
        track["categories"].append({"id": item.get("categoryId", int(path_category, 16)),
                                    "url": checked_url(link, ".json"), "count": item.get("ghostCount", 0)})
    return sort_tracks(tracks.values())


def cache_path(speed):
    if speed not in ("150cc", "200cc"):
        raise ValueError("Invalid engine class")
    return CACHE_DIR / f"tracks-{speed}.json"


def read_track_cache(speed):
    """Return a validated cached catalog, or None if it cannot be used."""
    try:
        with cache_path(speed).open("r", encoding="utf-8") as source:
            data = json.load(source)
        if not isinstance(data, dict) or data.get("version") != CACHE_VERSION or data.get("speed") != speed:
            return None
        tracks = data.get("tracks")
        if not isinstance(tracks, list) or not tracks:
            return None
        for track in tracks:
            if (not isinstance(track, dict) or not isinstance(track.get("name"), str)
                    or not isinstance(track.get("id"), str)
                    or not isinstance(track.get("version", ""), str)
                    or not isinstance(track.get("categories"), list) or not track["categories"]):
                return None
            for category in track["categories"]:
                if (not isinstance(category, dict) or not isinstance(category.get("id"), int)
                        or not isinstance(category.get("count"), int) or category["count"] < 0):
                    return None
                checked_url(category.get("url"), ".json")
        return sort_tracks(tracks)
    except (OSError, ValueError, TypeError):
        return None


def write_track_cache(speed, tracks):
    """Atomically replace the cache so interrupted writes retain the old list."""
    path = cache_path(speed)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp_path = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                         prefix=".tracks-", suffix=".tmp", delete=False) as output:
            temp_path = Path(output.name)
            json.dump({"version": CACHE_VERSION, "speed": speed,
                       "saved_at": datetime.now(timezone.utc).isoformat(), "tracks": tracks}, output,
                      ensure_ascii=False, separators=(",", ":"))
        os.replace(temp_path, path)
    finally:
        if temp_path is not None:
            temp_path.unlink(missing_ok=True)


def search_ghosts(leaderboard, kind, lap, limit, cancel, progress,
                  target=None, direct_links=(), track_id=None, category_id=None):
    """Rank all examined ghosts; completeness is false on limits or errors.

    Each leaderboard entry requires a separate JSON request for its lap times.
    Chadsoft's splits are individual laps, not cumulative times.
    """
    candidates, failures, scanned, offset = [], 0, 0, 0
    seen = set()
    complete = False
    def candidate_from_detail(detail, row, direct=False):
        if track_id and detail.get("trackId") != track_id:
            return None
        if not direct and category_id is not None and detail.get("categoryId", 0) != category_id:
            return None
        splits = detail.get("splitsSimple")
        if not isinstance(splits, list) or len(splits) < lap:
            return None
        times = [parse_time(value) for value in (splits[lap - 1:lap] if kind == "BKS" else splits[:lap])]
        if any(value is None or value <= 0 for value in times):
            return None
        score = times[-1] if kind == "BKS" else sum(times, Decimal(0))
        if target is not None and score < target:
            return None
        return {"score": score, "player": detail.get("player") or row.get("player") or "Unknown",
                "url": checked_url(detail.get("href") or row.get("href"), ".rkg"),
                "time_only": bool(detail.get("isTimeOnly")),
                "hash": str(detail.get("hash") or row.get("hash") or "ghost")}

    def add_candidate(detail, row, direct=False):
        candidate = candidate_from_detail(detail, row, direct)
        if not candidate or candidate["url"] in seen:
            return False
        seen.add(candidate["url"])
        candidates.append(candidate)
        if target is not None and candidate["score"] == target and not candidate["time_only"]:
            try:
                if get_bytes(candidate["url"]).startswith(b"RKGD"):
                    candidate["verified"] = True
                    return True
            except (OSError, ValueError):
                pass
        return False

    for link in direct_links:
        if cancel.is_set():
            break
        try:
            if add_candidate(get_json(checked_url(link, ".json")), {}, direct=True):
                return candidates, False, scanned, failures
        except (OSError, ValueError, TypeError, KeyError):
            pass
    while not cancel.is_set() and (limit == 0 or scanned < limit):
        count = PAGE_SIZE if limit == 0 else min(PAGE_SIZE, limit - scanned)
        separator = "&" if "?" in leaderboard else "?"
        try:
            page = get_json(leaderboard + separator + urlencode({"start": offset, "limit": count}))
            rows = page.get("ghosts")
            if not isinstance(rows, list):
                raise ValueError("Leaderboard response has no ghost list")
        except (OSError, ValueError, TypeError) as exc:
            failures += 1
            progress(f"Could not read leaderboard page: {exc}")
            break
        if not rows:
            complete = True
            break
        total = page.get("ghostCount")
        for row in rows:
            if cancel.is_set():
                break
            scanned += 1
            try:
                detail_url = checked_url(row.get("_links", {}).get("item", {}).get("href"), ".json")
                detail = get_json(detail_url)
                if add_candidate(detail, row):
                    candidates.sort(key=lambda c: (c["score"], c["hash"]))
                    return candidates, False, scanned, failures
            except (OSError, ValueError, TypeError, KeyError) as exc:
                failures += 1
                progress(f"Could not read ghost {scanned}: {exc}")
            finally:
                count_text = f" of {total:,}" if isinstance(total, int) else ""
                progress(f"Checked {scanned:,}{count_text} ghosts; {len(candidates):,} matching, {failures:,} failed.")
        offset += len(rows)
        if cancel.is_set():
            break
        if (isinstance(total, int) and offset >= total) or len(rows) < count:
            complete = True
            break
    candidates.sort(key=lambda c: (c["score"], c["hash"]))
    return candidates, complete and failures == 0, scanned, failures


def safe_filename(value):
    value = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", value).strip(" .")
    return value[:100] or "ghost"


class GhostFinder(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("BKS / BKP Ghost Finder")
        self.geometry("960x720")
        self.minsize(720, 570)
        self.events = queue.Queue()
        self.cancel = threading.Event()
        self.busy = False
        self.tracks, self.visible, self.categories, self.results = [], [], [], []
        self.sheet_records = None
        self.available_records = []
        self.speed = tk.StringVar(value="150cc")
        self.filter = tk.StringVar()
        self.kind = tk.StringVar(value="BKS")
        self.lap = tk.StringVar(value="1")
        self.limit = tk.StringVar(value="0")
        self.status = tk.StringVar(value="Load the track list to begin.")
        self.summary = tk.StringVar()
        self.locked_widgets = []
        self._build()
        self.filter.trace_add("write", lambda *_: self.filter_tracks())
        self.after(100, self.process_events)
        self.load_tracks()

    def _build(self):
        self.columnconfigure(0, weight=1)
        self.rowconfigure(2, weight=1)
        header = ttk.Frame(self, padding=(16, 14, 16, 4))
        header.grid(row=0, column=0, sticky="ew")
        ttk.Label(header, text="BKS / BKP Ghost Finder", font=("Segoe UI", 18, "bold")).pack(anchor="w")
        ttk.Label(header, text="Find lap and pace ghosts from Chadsoft").pack(anchor="w")
        controls = ttk.Frame(self, padding=(16, 8))
        controls.grid(row=1, column=0, sticky="ew")
        controls.columnconfigure(3, weight=1)
        ttk.Label(controls, text="Engine").grid(row=0, column=0, sticky="w")
        self.speed_box = ttk.Combobox(controls, textvariable=self.speed, values=("150cc", "200cc"), state="readonly", width=9)
        self.speed_box.grid(row=0, column=1, sticky="w", padx=(6, 8))
        self.speed_box.bind("<<ComboboxSelected>>", lambda _: self.load_tracks())
        self.reload_button = ttk.Button(controls, text="Reload tracks", command=lambda: self.load_tracks(refresh=True))
        self.reload_button.grid(row=0, column=2, sticky="w")
        ttk.Label(controls, text="Filter tracks").grid(row=1, column=0, sticky="w", pady=(10, 0))
        filter_entry = ttk.Entry(controls, textvariable=self.filter)
        filter_entry.grid(row=1, column=1, columnspan=3, sticky="ew", padx=(6, 0), pady=(10, 0))
        body = ttk.Frame(self, padding=(16, 0))
        body.grid(row=2, column=0, sticky="nsew")
        body.columnconfigure(0, weight=1)
        body.columnconfigure(1, weight=2)
        body.rowconfigure(1, weight=1)
        ttk.Label(body, text="NINTENDO TRACKS").grid(row=0, column=0, sticky="w", pady=(4, 5))
        ttk.Label(body, text="SEARCH RESULTS").grid(row=0, column=1, sticky="w", padx=(14, 0), pady=(4, 5))
        left = ttk.Frame(body)
        left.grid(row=1, column=0, sticky="nsew")
        left.columnconfigure(0, weight=1)
        left.rowconfigure(0, weight=1)
        self.track_list = tk.Listbox(left, exportselection=False, activestyle="none")
        self.track_list.grid(row=0, column=0, sticky="nsew")
        bar = ttk.Scrollbar(left, orient="vertical", command=self.track_list.yview)
        bar.grid(row=0, column=1, sticky="ns")
        self.track_list.configure(yscrollcommand=bar.set)
        self.track_list.bind("<<ListboxSelect>>", self.select_track)
        right = ttk.Frame(body)
        right.grid(row=1, column=1, sticky="nsew", padx=(14, 0))
        right.columnconfigure(1, weight=1)
        right.rowconfigure(6, weight=1)
        ttk.Label(right, text="Category").grid(row=0, column=0, sticky="w", pady=4)
        self.category_box = ttk.Combobox(right, state="readonly")
        self.category_box.grid(row=0, column=1, columnspan=3, sticky="ew", pady=4)
        self.category_box.bind("<<ComboboxSelected>>", lambda _: self.update_records())
        ttk.Label(right, text="Find").grid(row=1, column=0, sticky="w", pady=4)
        modes = ttk.Frame(right)
        modes.grid(row=1, column=1, columnspan=3, sticky="w")
        radio_buttons = []
        for text, value in (("BKS (lap)", "BKS"), ("BKP (pace)", "BKP")):
            radio = ttk.Radiobutton(modes, text=text, value=value, variable=self.kind, command=self.update_records)
            radio.pack(side="left", padx=(0, 10))
            radio_buttons.append(radio)
        ttk.Label(right, text="Lap").grid(row=2, column=0, sticky="w", pady=4)
        self.lap_box = ttk.Combobox(right, textvariable=self.lap, values=("1", "2", "3"), width=6, state="readonly")
        self.lap_box.grid(row=2, column=1, sticky="w", pady=4)
        self.lap_box.bind("<<ComboboxSelected>>", lambda _: self.update_records())
        ttk.Label(right, text="Sheet record").grid(row=3, column=0, sticky="w", pady=4)
        self.record_box = ttk.Combobox(right, state="readonly")
        self.record_box.grid(row=3, column=1, columnspan=3, sticky="ew", pady=4)
        self.record_box.bind("<<ComboboxSelected>>", lambda _: self.select_record())
        ttk.Label(right, text="Ghosts to check").grid(row=4, column=0, sticky="w", pady=4)
        limit_entry = ttk.Entry(right, textvariable=self.limit, width=9)
        limit_entry.grid(row=4, column=1, sticky="w", pady=4)
        ttk.Label(right, text="0 = all; large searches can take a long time").grid(row=4, column=2, columnspan=2, sticky="w")
        buttons = ttk.Frame(right)
        buttons.grid(row=5, column=0, columnspan=4, sticky="ew", pady=8)
        self.search_button = ttk.Button(buttons, text="Find ghosts", command=self.start_search)
        self.search_button.pack(side="left")
        self.cancel_button = ttk.Button(buttons, text="Cancel", command=self.cancel.set, state="disabled")
        self.cancel_button.pack(side="left", padx=6)
        self.download_button = ttk.Button(buttons, text="Download best available", command=self.download, state="disabled")
        self.download_button.pack(side="left")
        result_frame = ttk.Frame(right)
        result_frame.grid(row=6, column=0, columnspan=4, sticky="nsew")
        result_frame.columnconfigure(0, weight=1)
        result_frame.rowconfigure(0, weight=1)
        self.table = ttk.Treeview(result_frame, columns=("rank", "time", "player", "availability"), show="headings")
        for col, title, width in (("rank", "#", 40), ("time", "Time", 150), ("player", "Player", 170), ("availability", "Ghost", 100)):
            self.table.heading(col, text=title)
            self.table.column(col, width=width, minwidth=40, stretch=col == "player")
        self.table.grid(row=0, column=0, sticky="nsew")
        bar2 = ttk.Scrollbar(result_frame, orient="vertical", command=self.table.yview)
        bar2.grid(row=0, column=1, sticky="ns")
        self.table.configure(yscrollcommand=bar2.set)
        footer = ttk.Frame(self, padding=16)
        footer.grid(row=3, column=0, sticky="ew")
        ttk.Label(footer, textvariable=self.summary, wraplength=900).pack(anchor="w")
        ttk.Label(footer, textvariable=self.status, wraplength=900).pack(anchor="w", pady=(5, 0))
        self.locked_widgets = [(self.speed_box, "readonly"), (self.reload_button, "normal"),
                               (filter_entry, "normal"), (self.track_list, "normal"),
                               (self.category_box, "readonly"), (self.lap_box, "readonly"),
                               (self.record_box, "readonly"),
                               (limit_entry, "normal"), (self.search_button, "normal")]
        self.locked_widgets.extend((radio, "normal") for radio in radio_buttons)
        self.clear_results()

    def clear_results(self):
        self.results = []
        self.table.delete(*self.table.get_children())
        self.download_button.configure(state="disabled")
        self.summary.set("BKS: selected lap. BKP: first two laps combined. Choose a matching Chadsoft category and sheet strategy.")

    def filter_tracks(self):
        needle = self.filter.get().casefold()
        self.visible = [t for t in self.tracks if needle in (t["name"] + " " + t["id"] + " " + t.get("version", "")).casefold()]
        self.track_list.delete(0, "end")
        for track in self.visible:
            version = f" ({track['version']})" if track.get("version") else ""
            self.track_list.insert("end", f"{track['name']}{version}  [{track['id'][:8]}]")
        self.categories = []
        self.category_box.configure(values=())
        self.category_box.set("")
        self.available_records = []
        self.record_box.configure(values=())
        self.record_box.set("")
        self.clear_results()

    def select_track(self, _event=None):
        selection = self.track_list.curselection()
        if not selection:
            return
        self.categories = self.visible[selection[0]]["categories"]
        self.category_box.configure(values=[f"{CATEGORIES.get(c['id'], 'Category')} (ID {c['id']}, {c['count']:,} ghosts)" for c in self.categories])
        if self.categories:
            self.category_box.current(0)
        self.update_records()
        if self.speed.get() == "150cc" and self.sheet_records is None and not self.busy:
            self.status.set("Loading published BKS and BKP spreadsheet records…")
            def work():
                try:
                    records = {kind: parse_sheet_records(load_sheet_rows(gid), kind)
                               for kind, gid in (("BKS", 0), ("BKP", 1881633803))}
                    if not all(records.values()):
                        raise ValueError("Spreadsheet format was not recognized")
                    if not self.cancel.is_set():
                        self.events.put(("sheet_records", records))
                except (OSError, ValueError, UnicodeError) as exc:
                    self.events.put(("error", f"Could not load spreadsheet records: {exc}. Select a track again to retry."))
            self.run_job(work)

    def update_records(self):
        self.clear_results()
        self.lap_box.configure(state="readonly" if self.kind.get() == "BKS" and not self.busy else "disabled")
        self.available_records = []
        self.record_box.set("")
        selection = self.track_list.curselection()
        selected_category = self.category_box.current()
        is_tas = selected_category >= 0 and self.categories[selected_category]["id"] in (3, 7)
        if self.speed.get() == "150cc" and self.sheet_records and selection and not is_tas:
            name = normalized_track(self.visible[selection[0]]["name"])
            self.available_records = [r for r in self.sheet_records[self.kind.get()] if r["track"] == name]
            category_index = self.category_box.current()
            category_id = self.categories[category_index]["id"] if category_index >= 0 else None
            def sort_key(record):
                score = record["times"][int(self.lap.get()) - 1] if self.kind.get() == "BKS" else sum(record["times"], Decimal(0))
                return (not sheet_category_matches(record["category"], category_id), score)
            self.available_records.sort(key=sort_key)
        labels = []
        for record in self.available_records:
            score = record["times"][int(self.lap.get()) - 1] if self.kind.get() == "BKS" else sum(record["times"], Decimal(0))
            player = record["players"][int(self.lap.get()) - 1] if self.kind.get() == "BKS" else record["players"][0]
            labels.append(f"{record['category']} | {record['vehicle']} | {record['strategy']} | {display_time(score)} | {player}")
        self.record_box.configure(values=labels)
        if labels:
            self.record_box.current(0)
            self.select_record()

    def select_record(self):
        self.clear_results()
        index = self.record_box.current()
        if index < 0 or index >= len(self.available_records):
            return
        name = self.available_records[index]["category"].casefold()
        ids = {c["id"] for c in self.categories}
        suggested = None
        current = self.category_box.current()
        if current >= 0 and sheet_category_matches(name, self.categories[current]["id"]):
            pass
        elif name.startswith("no shortcut") and 2 in ids:
            suggested = 2
        elif name.startswith("shortcut") and 16 in ids:
            suggested = 16
        elif name.startswith("glitch") and 1 in ids:
            suggested = 1
        elif name.startswith("no glitch") and 0 in ids:
            suggested = 0
        elif name.startswith("no glitch") and 2 in ids:
            suggested = 2
        elif name.startswith("no shortcut") and 0 in ids:
            suggested = 0
        elif name == "normal" and 0 in ids:
            suggested = 0
        if suggested is not None:
            self.category_box.current(next(i for i, c in enumerate(self.categories) if c["id"] == suggested))
        self.status.set("Check the Chadsoft category: spreadsheet strategies do not always map to one leaderboard.")

    def run_job(self, fn):
        if self.busy:
            return
        self.busy = True
        self.cancel.clear()
        for widget, _ in self.locked_widgets:
            widget.configure(state="disabled")
        self.cancel_button.configure(state="normal")
        self.download_button.configure(state="disabled")
        def worker():
            try:
                fn()
            except Exception as exc:
                self.events.put(("error", str(exc)))
            finally:
                self.events.put(("done", None))
        threading.Thread(target=worker, daemon=True).start()

    def load_tracks(self, refresh=False):
        if self.busy:
            return
        self.tracks = []
        self.filter_tracks()
        speed = self.speed.get()
        self.status.set(f"Loading {speed} track list…")
        url = ROOT + ("original-track-leaderboards-200cc.json" if speed == "200cc" else "original-track-leaderboards.json")
        def work():
            cached = read_track_cache(speed)
            if cached is not None and not refresh:
                self.events.put(("tracks", (cached, "Loaded from saved cache; use Reload tracks to update.")))
                return
            self.events.put(("status", f"Downloading {speed} track list from Chadsoft…"))
            try:
                data = get_json(url)
                if not isinstance(data, dict) or not isinstance(data.get("leaderboards"), list):
                    raise ValueError("Chadsoft returned an invalid track list")
                tracks = index_tracks(data)
                if not tracks:
                    raise ValueError("Chadsoft returned an empty track list")
            except (OSError, ValueError, TypeError, KeyError) as exc:
                if self.cancel.is_set():
                    if cached is not None:
                        self.events.put(("tracks", (cached, "Refresh cancelled; using saved cache.")))
                    else:
                        self.events.put(("status", "Track loading cancelled."))
                elif cached is not None:
                    self.events.put(("tracks", (cached, f"Refresh failed; using saved cache: {exc}")))
                else:
                    self.events.put(("error", f"Could not load tracks: {exc}"))
                return
            if self.cancel.is_set():
                if cached is not None:
                    self.events.put(("tracks", (cached, "Refresh cancelled; using saved cache.")))
                else:
                    self.events.put(("status", "Track loading cancelled."))
                return
            try:
                write_track_cache(speed, tracks)
                notice = "Saved for next time; use Reload tracks to update."
            except OSError as exc:
                notice = f"Loaded, but could not save track cache: {exc}"
            self.events.put(("tracks", (tracks, notice)))
        self.run_job(work)

    def start_search(self):
        selection = self.track_list.curselection()
        cat = self.category_box.current()
        if not selection or cat < 0:
            messagebox.showinfo("Choose a track", "Select a track and category first.")
            return
        try:
            limit = int(self.limit.get())
            if limit < 0:
                raise ValueError
        except ValueError:
            messagebox.showerror("Invalid limit", "Enter a nonnegative whole number; 0 searches all ghosts.")
            return
        kind = self.kind.get()
        lap = int(self.lap.get()) if kind == "BKS" else 2
        track, category = self.visible[selection[0]], self.categories[cat]
        record = None
        target = None
        links = []
        if self.speed.get() == "150cc" and category["id"] not in (3, 7):
            record_index = self.record_box.current()
            if not self.sheet_records or record_index < 0:
                messagebox.showinfo("Choose a sheet record", "Select a spreadsheet record for this track. If the records did not load, select the track again to retry.")
                return
            record = self.available_records[record_index]
            target = record["times"][lap - 1] if kind == "BKS" else sum(record["times"], Decimal(0))
            links = record["links"][lap - 1] if kind == "BKS" else record["links"][0]
        self.clear_results()
        self.status.set("Searching for the sheet record or the next slower ghost…" if target is not None else "Searching Chadsoft without a spreadsheet target…")
        def work():
            result = search_ghosts(category["url"], kind, lap, limit, self.cancel,
                                   lambda message: self.events.put(("status", message)),
                                   target=target, direct_links=links, track_id=track["id"], category_id=category["id"])
            self.events.put(("results", (result, track["name"], kind, lap, target, record)))
        self.run_job(work)

    def download(self):
        if not self.results:
            return
        dest = filedialog.askdirectory(title="Choose a folder for the ghost")
        if not dest:
            return
        results = list(self.results)
        track, kind, lap = self.result_track, self.result_kind, self.result_lap
        self.status.set("Downloading the best available ghost…")
        def work():
            errors = []
            for rank, candidate in enumerate(results, 1):
                if self.cancel.is_set():
                    self.events.put(("status", "Download cancelled."))
                    return
                if candidate["time_only"]:
                    continue
                try:
                    data = get_bytes(candidate["url"])
                    if not data.startswith(b"RKGD"):
                        raise ValueError("Response is not an RKG ghost")
                    filename = safe_filename(f"{track} {kind} lap {lap} {candidate['player']} {candidate['hash'][:12]}") + ".rkg"
                    path = Path(dest) / filename
                    with open(path, "xb") as output:
                        output.write(data)
                    self.events.put(("downloaded", (str(path), rank, candidate)))
                    return
                except FileExistsError:
                    self.events.put(("error", f"File already exists; choose another folder or rename the existing file: {path}"))
                    return
                except (OSError, ValueError) as exc:
                    errors.append(str(exc))
                    self.events.put(("status", f"Rank {rank} unavailable; trying the next ghost…"))
            self.events.put(("error", "No downloadable ghost was found among the scanned results." + (" Last error: " + errors[-1] if errors else "")))
        self.run_job(work)

    def process_events(self):
        try:
            while True:
                action, payload = self.events.get_nowait()
                if action == "status":
                    self.status.set(payload)
                elif action == "tracks":
                    tracks, notice = payload
                    self.tracks = tracks
                    self.track_list.configure(state="normal")
                    self.filter_tracks()
                    self.track_list.configure(state="disabled")
                    self.status.set(f"{len(tracks):,} tracks. {notice}")
                elif action == "sheet_records":
                    self.sheet_records = payload
                    self.update_records()
                    self.status.set("Spreadsheet records loaded. Choose a sheet strategy and the corresponding Chadsoft category.")
                elif action == "results":
                    (self.results, complete, scanned, failures), self.result_track, self.result_kind, self.result_lap, target, record = payload
                    for rank, candidate in enumerate(self.results, 1):
                        self.table.insert("", "end", values=(rank, display_time(candidate["score"]), candidate["player"], "Time only" if candidate["time_only"] else "Available*"))
                    state = "Complete" if complete else "PARTIAL — not necessarily the overall best"
                    if record:
                        exact = any(c.get("verified") and c["score"] == target for c in self.results)
                        state = "Exact sheet time found" if exact else state
                        self.summary.set(f"Sheet target: {display_time(target)} ({record['category']}, {record['vehicle']}, {record['strategy']}). {state}: {scanned:,} checked; {failures:,} failed.")
                        self.status.set("Fallbacks match the selected Chadsoft category and time; sheet strategy is not verified. Download skips unavailable ghosts.")
                    else:
                        self.summary.set(f"No spreadsheet target for this engine/category. {state}: {scanned:,} checked, {len(self.results):,} matching, {failures:,} failed.")
                        self.status.set("Download tries ranked ghosts in order, skipping unavailable files.")
                elif action == "downloaded":
                    path, rank, candidate = payload
                    self.status.set(f"Saved rank {rank}: {candidate['player']} — {display_time(candidate['score'])}")
                    messagebox.showinfo("Ghost downloaded", f"Saved rank {rank} ({display_time(candidate['score'])}) to:\n{path}")
                elif action == "error":
                    self.status.set("Operation failed.")
                    messagebox.showerror("Ghost Finder", payload)
                elif action == "done":
                    self.busy = False
                    for widget, state in self.locked_widgets:
                        widget.configure(state=state)
                    if self.kind.get() == "BKP":
                        self.lap_box.configure(state="disabled")
                    self.cancel_button.configure(state="disabled")
                    self.download_button.configure(state="normal" if self.results else "disabled")
        except queue.Empty:
            pass
        self.after(100, self.process_events)


if __name__ == "__main__":
    GhostFinder().mainloop()