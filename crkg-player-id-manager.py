#!/usr/bin/env python3
"""Scan CRKG player IDs and write edited copies without modifying originals."""
from __future__ import annotations

import re
import struct
import tkinter as tk
import zlib
from dataclasses import dataclass
from pathlib import Path
from tkinter import filedialog, messagebox, ttk

RKG_HEADER_SIZE = 0x88
RKG_INPUT_CAPACITY = 0x2774
SUPPORTED_VERSIONS = (1, 2, 3, 5, 6, 7)


def parse_player_id(data: bytes) -> tuple[bytes, int]:
    """Validate the RKG/CKGD framing and CRCs; return the ID and its offset."""
    if len(data) < RKG_HEADER_SIZE or data[:4] != b"RKGD":
        raise ValueError("Missing or truncated RKGD header.")
    if int.from_bytes(data[0x0E:0x10], "big") > RKG_INPUT_CAPACITY:
        raise ValueError("RKG input length exceeds the maximum.")
    if data[0x0C] & 0x08:
        if len(data) < RKG_HEADER_SIZE + 4:
            raise ValueError("Missing compressed input length.")
        length = int.from_bytes(data[RKG_HEADER_SIZE:RKG_HEADER_SIZE + 4], "big")
        if not 4 <= length <= RKG_INPUT_CAPACITY:
            raise ValueError("Invalid compressed input length.")
        base_length = RKG_HEADER_SIZE + 4 + ((length + 3) & ~3) + 4
    else:
        base_length = RKG_HEADER_SIZE + RKG_INPUT_CAPACITY + 4
    if len(data) < base_length + 12:
        raise ValueError("RKG base or CKGD footer is truncated.")
    if data[-8:-4] != b"CKGD":
        raise ValueError("No CKGD footer found.")
    stored_length = int.from_bytes(data[-12:-8], "big")
    if stored_length not in (0xD0, 0xE0):
        raise ValueError(f"Unsupported CKGD length: 0x{stored_length:X}.")
    payload_length = stored_length - 8
    payload_start = len(data) - 12 - payload_length
    if payload_start != base_length:
        raise ValueError("CKGD footer does not follow the RKG base CRC.")
    version = data[-12 - 1]  # CKGD field 0x08, immediately before the length.
    if version not in SUPPORTED_VERSIONS or (version >= 7) != (stored_length == 0xE0):
        raise ValueError(f"Unsupported CKGD version/length combination: {version}.")
    for offset, label in ((base_length - 4, "RKG base"), (len(data) - 4, "CRKG file")):
        stored = int.from_bytes(data[offset:offset + 4], "big")
        actual = zlib.crc32(data[:offset]) & 0xFFFFFFFF
        if stored != actual:
            raise ValueError(f"{label} CRC mismatch (stored {stored:08X}, calculated {actual:08X}).")
    # CKGD offsets count backwards from its magic, as in the CRKG editor.
    id_offset = payload_start + payload_length - (0x6C + 8 - 8)
    return data[id_offset:id_offset + 8], id_offset


def parse_id(text: str) -> bytes:
    text = "".join(text.split())
    if not re.fullmatch(r"[0-9a-fA-F]{16}", text):
        raise ValueError("Player ID must be exactly 16 hexadecimal characters.")
    return bytes.fromhex(text)


def change_player_id(data: bytes, player_id: bytes) -> bytes:
    if len(player_id) != 8:
        raise ValueError("Player ID must be exactly 8 bytes.")
    _old_id, offset = parse_player_id(data)
    content = bytearray(data[:-4])
    content[offset:offset + 8] = player_id
    result = bytes(content) + struct.pack(">I", zlib.crc32(content) & 0xFFFFFFFF)
    parse_player_id(result)
    return result


def write_unique_copy(directory: Path, source: Path, data: bytes) -> Path:
    """Create a new file, avoiding both existing files and duplicate basenames."""
    number = 1
    while True:
        suffix = "" if number == 1 else f" ({number})"
        target = directory / f"{source.stem}{suffix}{source.suffix}"
        try:
            with target.open("xb") as output:
                try:
                    output.write(data)
                except OSError:
                    output.close()
                    target.unlink(missing_ok=True)
                    raise
            return target
        except FileExistsError:
            number += 1


@dataclass
class ScanResult:
    path: Path
    player_id: bytes | None
    error: str = ""


class PlayerIdManager:
    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        root.title("CRKG Player ID Manager")
        root.geometry("1040x670")
        root.minsize(720, 480)
        self.results: dict[Path, ScanResult] = {}
        self.scope = tk.StringVar(value="matching")
        self.old_id = tk.StringVar()
        self.new_id = tk.StringVar()
        self.recursive = tk.BooleanVar(value=True)
        self.status = tk.StringVar(value="Add CRKG files or a folder to scan.")
        self._build_ui()

    def _build_ui(self) -> None:
        outer = ttk.Frame(self.root, padding=12)
        outer.pack(fill="both", expand=True)
        ttk.Label(outer, text="CRKG Player ID Manager", font=("Segoe UI", 17, "bold")).pack(anchor="w")
        ttk.Label(outer, text="Scan IDs, then create edited copies. Original files are never overwritten.").pack(anchor="w", pady=(2, 10))
        toolbar = ttk.Frame(outer)
        toolbar.pack(fill="x", pady=(0, 8))
        ttk.Button(toolbar, text="Add files…", command=self.add_files).pack(side="left")
        ttk.Button(toolbar, text="Add folder…", command=self.add_folder).pack(side="left", padx=6)
        ttk.Checkbutton(toolbar, text="Include subfolders", variable=self.recursive).pack(side="left", padx=5)
        ttk.Button(toolbar, text="Rescan", command=self.rescan).pack(side="left", padx=6)
        ttk.Button(toolbar, text="Clear", command=self.clear).pack(side="left")

        pane = ttk.Panedwindow(outer, orient="horizontal")
        pane.pack(fill="both", expand=True)
        left = ttk.LabelFrame(pane, text="Player IDs (select one to filter edits)", padding=5)
        right = ttk.LabelFrame(pane, text="Scanned files", padding=5)
        pane.add(left, weight=1)
        pane.add(right, weight=3)
        self.ids = ttk.Treeview(left, columns=("id", "count"), show="headings", selectmode="browse")
        self.ids.heading("id", text="Player ID")
        self.ids.heading("count", text="Files")
        self.ids.column("id", width=160, anchor="w")
        self.ids.column("count", width=55, anchor="center", stretch=False)
        self.ids.pack(fill="both", expand=True)
        self.ids.bind("<<TreeviewSelect>>", self.select_id)
        files_frame = ttk.Frame(right)
        files_frame.pack(fill="both", expand=True)
        self.files = ttk.Treeview(files_frame, columns=("id", "path", "status"), show="headings")
        for name, title, width in (("id", "Player ID", 145), ("path", "File", 340), ("status", "Status", 240)):
            self.files.heading(name, text=title)
            self.files.column(name, width=width, minwidth=80)
        yscroll = ttk.Scrollbar(files_frame, orient="vertical", command=self.files.yview)
        xscroll = ttk.Scrollbar(files_frame, orient="horizontal", command=self.files.xview)
        self.files.configure(yscrollcommand=yscroll.set, xscrollcommand=xscroll.set)
        yscroll.pack(side="right", fill="y")
        xscroll.pack(side="bottom", fill="x")
        self.files.pack(fill="both", expand=True)

        edit = ttk.LabelFrame(outer, text="Batch edit", padding=10)
        edit.pack(fill="x", pady=(10, 5))
        ttk.Radiobutton(edit, text="Only files with ID:", variable=self.scope, value="matching").grid(row=0, column=0, sticky="w")
        ttk.Entry(edit, textvariable=self.old_id, width=22).grid(row=0, column=1, sticky="w", padx=6)
        ttk.Radiobutton(edit, text="All valid scanned files", variable=self.scope, value="all").grid(row=0, column=2, sticky="w", padx=10)
        ttk.Label(edit, text="New player ID:").grid(row=1, column=0, sticky="w", pady=(8, 0))
        ttk.Entry(edit, textvariable=self.new_id, width=22).grid(row=1, column=1, sticky="w", padx=6, pady=(8, 0))
        ttk.Button(edit, text="Save edited copies…", command=self.save_copies).grid(row=1, column=2, sticky="w", padx=10, pady=(8, 0))
        ttk.Label(edit, text="IDs are 16 hexadecimal characters. Existing output files are not overwritten.").grid(row=2, column=0, columnspan=3, sticky="w", pady=(8, 0))
        ttk.Label(outer, textvariable=self.status).pack(anchor="w")

    def scan_paths(self, paths: list[Path]) -> None:
        added = 0
        for path in paths:
            path = path.resolve()
            if path in self.results:
                continue
            try:
                data = path.read_bytes()
                player_id, _offset = parse_player_id(data)
                result = ScanResult(path, player_id)
            except (OSError, ValueError) as error:
                result = ScanResult(path, None, str(error))
            self.results[path] = result
            added += 1
        self.refresh()
        self.status.set(f"Scanned {added} new file(s). {len(self.results)} total; invalid files are listed with their error.")

    def add_files(self) -> None:
        paths = filedialog.askopenfilenames(parent=self.root, title="Choose CRKG files", filetypes=(("RKG / CRKG files", "*.rkg *.crkg"), ("All files", "*.*")))
        if paths:
            self.scan_paths([Path(path) for path in paths])

    def add_folder(self) -> None:
        folder = filedialog.askdirectory(parent=self.root, title="Choose folder containing ghosts")
        if not folder:
            return
        directory = Path(folder)
        iterator = directory.rglob("*") if self.recursive.get() else directory.iterdir()
        try:
            paths = sorted(path for path in iterator if path.is_file() and path.suffix.lower() in (".rkg", ".crkg"))
            if not paths:
                messagebox.showinfo("No files found", "No .rkg or .crkg files were found.", parent=self.root)
                return
            self.scan_paths(paths)
        except OSError as error:
            messagebox.showerror("Could not scan folder", str(error), parent=self.root)

    def rescan(self) -> None:
        paths = list(self.results)
        self.results.clear()
        self.scan_paths(paths)

    def clear(self) -> None:
        self.results.clear()
        self.old_id.set("")
        self.refresh()
        self.status.set("List cleared.")

    def refresh(self) -> None:
        self.ids.delete(*self.ids.get_children())
        self.files.delete(*self.files.get_children())
        counts: dict[str, int] = {}
        for result in self.results.values():
            player_id = result.player_id.hex().upper() if result.player_id is not None else "—"
            if result.player_id is not None:
                counts[player_id] = counts.get(player_id, 0) + 1
            self.files.insert("", "end", values=(player_id, str(result.path), result.error or "OK"))
        for player_id, count in sorted(counts.items()):
            self.ids.insert("", "end", values=(player_id, count))

    def select_id(self, _event: tk.Event) -> None:
        selected = self.ids.selection()
        if selected:
            self.old_id.set(self.ids.item(selected[0], "values")[0])
            self.scope.set("matching")

    def save_copies(self) -> None:
        try:
            new_id = parse_id(self.new_id.get())
            old_id = parse_id(self.old_id.get()) if self.scope.get() == "matching" else None
        except ValueError as error:
            messagebox.showerror("Invalid player ID", str(error), parent=self.root)
            return
        matches = [result for result in self.results.values() if result.player_id is not None and (old_id is None or result.player_id == old_id)]
        if not matches:
            messagebox.showinfo("No matching files", "No valid scanned files match that player ID.", parent=self.root)
            return
        directory = filedialog.askdirectory(parent=self.root, title="Choose output folder for edited copies")
        if not directory:
            return
        output = Path(directory)
        if not messagebox.askyesno("Confirm batch edit", f"Create edited copies of {len(matches)} file(s) in:\n{output}\n\nOriginals and existing files will not be overwritten. Continue?", parent=self.root):
            return
        written = 0
        failures: list[str] = []
        for result in matches:
            try:
                data = result.path.read_bytes()
                current_id, _offset = parse_player_id(data)
                if current_id != result.player_id:
                    raise ValueError("Player ID changed since scanning; rescan and try again.")
                updated = change_player_id(data, new_id)
                write_unique_copy(output, result.path, updated)
                written += 1
            except (OSError, ValueError) as error:
                failures.append(f"{result.path}: {error}")
        self.status.set(f"Created {written} edited copy/copies; {len(failures)} failed.")
        if failures:
            details = "\n".join(failures[:10])
            if len(failures) > 10:
                details += f"\n… and {len(failures) - 10} more."
            messagebox.showwarning("Batch edit finished", f"Created {written} of {len(matches)} copies in:\n{output}\n\nFailed:\n{details}", parent=self.root)
        else:
            messagebox.showinfo("Batch edit complete", f"Created {written} edited copy/copies in:\n{output}", parent=self.root)


def main() -> None:
    root = tk.Tk()
    PlayerIdManager(root)
    root.mainloop()


if __name__ == "__main__":
    main()
