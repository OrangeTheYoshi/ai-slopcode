#!/usr/bin/env python3
"""Standalone editor for existing Mario Kart Wii CRKG CKGD footers."""
from __future__ import annotations

import math
import struct
import tkinter as tk
import binascii
from datetime import date, datetime, timedelta, timezone
import zlib
from pathlib import Path
from tkinter import filedialog, messagebox, ttk

RKG_HEADER_SIZE = 0x88
RKG_INPUT_CAPACITY = 0x2774
CKGD_MAGIC = b"CKGD"
SUPPORTED_VERSIONS = (1, 2, 3, 5, 6, 7)

FLAG_SPECS = {
    "Respawn": (0x0A, 0, 1),
    "Mii name replaced": (0x0A, 1, 1),
    "Mii data replaced": (0x0A, 2, 1),
    "Potentially cheated": (0x0A, 3, 1),
    "Potential rapidfire": (0x0A, 4, 1),
    "Potential slowdown": (0x0A, 5, 1),
    "Out of bounds": (0x0A, 6, 1),
    "Cannoned": (0x0A, 7, 1),
    "Final lap dubious intersection": (0x0F, 0, 2),
    "WUP-028 (USB Gamecube) enabled": (0x0F, 1, 2),
    "My Stuff used": (0x0F, 2, 3),
    "My Stuff enabled": (0x0F, 3, 3),
    "Anti-TAS deliberately disabled": (0x0F, 4, 7),
}
OPAQUE_FIELDS = {
    "Padding bits at 0x0F": (0x0F, 1, 1),
    "Padding at 0x61 (split flags are separate)": (0x61, 2, 1),
    "Security data at 0x50": (0x50, 12, 5),
    "Security data at 0x5C": (0x5C, 5, 3),
    "Reserved data at 0x88": (0x88, 72, 1),
    "Anti-TAS data at 0xD0": (0xD0, 10, 7),
    "Unused data at 0xDA": (0xDA, 6, 7),
}


def align4(value: int) -> int:
    return (value + 3) & ~3


def rkg_base_length(data: bytes) -> int:
    if len(data) < RKG_HEADER_SIZE or data[:4] != b"RKGD":
        raise ValueError("File does not begin with a valid RKGD header.")
    input_length = int.from_bytes(data[0x0E:0x10], "big")
    if input_length > RKG_INPUT_CAPACITY:
        raise ValueError("RKG input length exceeds the documented maximum.")
    if data[0x0C] & 0x08:
        if len(data) < RKG_HEADER_SIZE + 4:
            raise ValueError("Compressed RKG is missing its input-size field.")
        compressed_length = int.from_bytes(data[RKG_HEADER_SIZE:RKG_HEADER_SIZE + 4], "big")
        if not 4 <= compressed_length <= RKG_INPUT_CAPACITY:
            raise ValueError("Compressed RKG input length is invalid.")
        end = RKG_HEADER_SIZE + 4 + align4(compressed_length) + 4
    else:
        end = RKG_HEADER_SIZE + RKG_INPUT_CAPACITY + 4
    if len(data) < end:
        raise ValueError("RKG base data or CRC is truncated.")
    return end


def verify_crc(data: bytes, crc_offset: int, description: str) -> None:
    stored = int.from_bytes(data[crc_offset:crc_offset + 4], "big")
    actual = zlib.crc32(data[:crc_offset]) & 0xFFFFFFFF
    if stored != actual:
        raise ValueError(f"{description} CRC mismatch (stored {stored:08X}, calculated {actual:08X}).")


def field_slice(payload_length: int, offset: int, size: int = 1) -> slice:
    """Convert a CKGD offset (counted backward from the CKGD marker) to bytes."""
    start = payload_length - (offset + size - 8)
    if start < 0 or start + size > payload_length:
        raise ValueError(f"CKGD field at offset 0x{offset:X} is outside this footer.")
    return slice(start, start + size)


def parse_crkg(data: bytes) -> tuple[int, bytes, int]:
    if len(data) < 16:
        raise ValueError("File is too small to contain a CRKG footer.")
    base_length = rkg_base_length(data)
    verify_crc(data, base_length - 4, "RKG base")
    verify_crc(data, len(data) - 4, "CRKG file")
    magic_offset = len(data) - 8
    if data[magic_offset:magic_offset + 4] != CKGD_MAGIC:
        raise ValueError("File does not end with a CKGD footer and CRC.")
    stored_length = int.from_bytes(data[magic_offset - 4:magic_offset], "big")
    if stored_length not in (0xD0, 0xE0):
        raise ValueError(f"Unsupported CKGD length: 0x{stored_length:X}.")
    payload_length = stored_length - 8
    payload_start = magic_offset - 4 - payload_length
    if payload_start != base_length:
        raise ValueError("CKGD footer does not immediately follow the RKG base CRC.")
    payload = data[payload_start:magic_offset - 4]
    version = payload[field_slice(len(payload), 0x08)][0]
    if version not in SUPPORTED_VERSIONS:
        raise ValueError(f"Unsupported CKGD version: {version}.")
    if (version >= 7) != (stored_length == 0xE0):
        raise ValueError("CKGD version and footer length do not match.")
    return base_length, payload, version


class CrkgEditor:
    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        self.root.title("CRKG Editor")
        self.root.minsize(720, 700)
        self.path: Path | None = None
        self.data: bytes | None = None
        self.payload: bytes | None = None
        self.version = 0
        self.vars: dict[str, tk.StringVar] = {}
        self.flag_vars: dict[str, tk.BooleanVar] = {}
        self.split_vars: list[tk.BooleanVar] = []
        self._build_ui()

    def _build_ui(self) -> None:
        outer = ttk.Frame(self.root, padding=12)
        outer.pack(fill="both", expand=True)
        toolbar = ttk.Frame(outer)
        toolbar.pack(fill="x", pady=(0, 8))
        ttk.Button(toolbar, text="Open CRKG…", command=self.open_file).pack(side="left")
        ttk.Button(toolbar, text="Save As…", command=self.save_as).pack(side="left", padx=6)
        ttk.Button(toolbar, text="Batch change player ID…", command=self.batch_edit_folder).pack(side="left")
        self.status = tk.StringVar(value="Open a CRKG file to edit its CKGD footer.")
        ttk.Label(toolbar, textvariable=self.status).pack(side="left", padx=8)

        canvas = tk.Canvas(outer, highlightthickness=0)
        scrollbar = ttk.Scrollbar(outer, orient="vertical", command=canvas.yview)
        canvas.configure(yscrollcommand=scrollbar.set)
        scrollbar.pack(side="right", fill="y")
        canvas.pack(side="left", fill="both", expand=True)
        self.form = ttk.Frame(canvas, padding=(4, 2, 16, 8))
        window = canvas.create_window((0, 0), window=self.form, anchor="nw")
        self.form.columnconfigure(1, weight=1)
        self.form.bind("<Configure>", lambda _event: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.bind("<Configure>", lambda event: canvas.itemconfigure(window, width=event.width))

        ttk.Label(self.form, text="CRKG Footer Editor", font=("Segoe UI", 17, "bold")).grid(
            row=0, column=0, columnspan=3, sticky="w", pady=(0, 4)
        )
        self.version_label = tk.StringVar(value="Footer version: —")
        ttk.Label(self.form, textvariable=self.version_label).grid(
            row=1, column=0, columnspan=3, sticky="w", pady=(0, 12)
        )
        rkg = ttk.LabelFrame(self.form, text="Normal RKG header", padding=8)
        rkg.grid(row=2, column=0, columnspan=3, sticky="ew", pady=6)
        self._entry_row(0, "Finish time minutes", "rkg_minutes", "0–127", rkg)
        self._entry_row(1, "Finish time seconds", "rkg_seconds", "0–59", rkg)
        self._entry_row(2, "Finish time milliseconds", "rkg_milliseconds", "0–999", rkg)
        self._entry_row(3, "Time-trial track slot ID", "rkg_track", "0–63", rkg)
        self._entry_row(4, "Vehicle ID", "rkg_vehicle", "0–63 (decimal or 0x hex)", rkg)
        self._entry_row(5, "Character ID", "rkg_character", "0–63 (decimal or 0x hex)", rkg)
        self._entry_row(6, "Recording date", "rkg_date", "YYYY-MM-DD", rkg)
        self._entry_row(7, "Controller ID", "rkg_controller", "0 Wheel, 1 Nunchuk, 2 Classic, 3 GameCube", rkg)
        self._entry_row(8, "Ghost type ID", "rkg_ghost_type", "0–127; see format notes", rkg)
        self._choice_row(9, "Drift type", "rkg_drift", "Manual or automatic", ("Manual", "Automatic"), rkg)
        self._entry_row(10, "Country code", "rkg_country", "0–255; 255 = hidden", rkg)
        self._entry_row(11, "State / province code", "rkg_state", "0–255; 255 = none/hidden", rkg)
        self._entry_row(12, "Location code", "rkg_location", "16-bit hex or decimal", rkg)
        self._entry_row(13, "Lap count", "rkg_lap_count", "0–5", rkg)
        for i in range(5):
            self._entry_row(14 + i, f"Lap {i + 1} split", f"rkg_lap{i}", "MM:SS.mmm", rkg)

        mii = ttk.LabelFrame(self.form, text="Mii data", padding=8)
        mii.grid(row=3, column=0, columnspan=3, sticky="ew", pady=6)
        self._entry_row(0, "Mii name", "mii_name", "Up to 10 characters", mii)
        self._entry_row(1, "Mii creator", "mii_creator", "Up to 10 characters", mii)
        self._entry_row(2, "Mii creation timestamp (UTC)", "mii_created", "YYYY-MM-DD HH:MM:SS (4-second precision)", mii)
        self._choice_row(3, "Mii type", "mii_type", "Normal, special, or foreign", ("Normal", "Special", "Foreign"), mii)
        self._choice_row(4, "Gender", "mii_gender", "", ("Male", "Female"), mii)
        self._entry_row(5, "Birthday month", "mii_month", "0 = unset; otherwise 1–12", mii)
        self._entry_row(6, "Birthday day", "mii_day", "0 = unset; otherwise valid day for month", mii)
        self._entry_row(7, "Favorite color ID", "mii_color", "0–11", mii)
        self._choice_row(8, "Favorite Mii", "mii_favorite", "", ("No", "Yes"), mii)
        self._entry_row(9, "Mii data (raw hex)", "mii_data", "74 bytes / 148 hex characters", mii, width=76)
        ttk.Label(mii, text="Raw hex remains available for other Mii properties; structured fields update it on save.", foreground="#666666").grid(
            row=10, column=0, columnspan=3, sticky="w", padx=2, pady=(2, 4)
        )

        self._entry_row(4, "Category byte", "category", "Decimal or 0x-prefixed hex")
        self._entry_row(5, "Shortcut definition byte", "shortcut", "Decimal or 0x-prefixed hex")
        for index in range(3):
            self._entry_row(6 + index, f"Mushroom {index + 1} lap (0 = unused)", f"mushroom{index}", "0–5")
        self._entry_row(9, "Disc region", "region", "J, E, or P")
        self._entry_row(10, "CTGP CORE version", "core", "8 hexadecimal characters")
        self._entry_row(11, "Player ID", "player", "16 hexadecimal characters")
        self._entry_row(12, "Track SHA1", "sha1", "40 hexadecimal characters")

        flags = ttk.LabelFrame(self.form, text="CTGP flags", padding=8)
        flags.grid(row=13, column=0, columnspan=3, sticky="ew", pady=6)
        for i, name in enumerate(FLAG_SPECS):
            self.flag_vars[name] = tk.BooleanVar(value=False)
            ttk.Checkbutton(flags, text=name, variable=self.flag_vars[name]).grid(
                row=i // 2, column=i % 2, sticky="w", padx=(2, 16), pady=2
            )

        splits = ttk.LabelFrame(self.form, text="Per-split dubious-intersection flags (v2+)", padding=8)
        splits.grid(row=14, column=0, columnspan=3, sticky="ew", pady=6)
        for i in range(10):
            value = tk.BooleanVar(value=False)
            self.split_vars.append(value)
            ttk.Checkbutton(splits, text=f"Split {i + 1}", variable=value).grid(
                row=i // 5, column=i % 5, sticky="w", padx=8, pady=2
            )

        timing = ttk.LabelFrame(self.form, text="Timing", padding=8)
        timing.grid(row=15, column=0, columnspan=3, sticky="ew", pady=6)
        self._entry_row(0, "Pause duration (RTC ticks)", "pause", "Unsigned 64-bit integer", timing)
        self._entry_row(1, "Start RTC ticks", "start", "Unsigned 64-bit integer", timing)
        self._entry_row(2, "End RTC ticks", "end", "Unsigned 64-bit integer", timing)
        for i in range(10):
            self._entry_row(3 + i, f"Lap {i + 1} exact-time difference (ms)", f"lap{i}", "Floating-point ms", timing)
        self._entry_row(13, "Finish exact-time difference (ms)", "finish", "Floating-point ms", timing)

        advanced = ttk.LabelFrame(self.form, text="Padding and opaque bytes", padding=8)
        advanced.grid(row=16, column=0, columnspan=3, sticky="ew", pady=6)
        ttk.Label(advanced, text="Hex values are preserved as stored; padding edits preserve documented flag bits.",
                  wraplength=560).grid(row=0, column=0, columnspan=3, sticky="w", pady=(0, 6))
        for i, (name, (_offset, size, _min_version)) in enumerate(OPAQUE_FIELDS.items(), start=1):
            self._entry_row(i, name, f"opaque{i}", f"{size} byte(s), hex", advanced, width=min(size * 2 + 3, 76))

        for widget in self.form.winfo_children():
            if isinstance(widget, ttk.LabelFrame):
                widget.columnconfigure(1, weight=1)

    def _entry_row(self, row: int, label: str, key: str, hint: str, parent=None, width: int = 34) -> None:
        container = parent or self.form
        variable = tk.StringVar()
        self.vars[key] = variable
        ttk.Label(container, text=label).grid(row=row, column=0, sticky="w", padx=(2, 8), pady=3)
        entry = ttk.Entry(container, textvariable=variable, width=width)
        entry.grid(row=row, column=1, sticky="ew", pady=3)
        ttk.Label(container, text=hint, foreground="#666666").grid(
            row=row, column=2, sticky="w", padx=(8, 2), pady=3
        )

    def _choice_row(
        self, row: int, label: str, key: str, hint: str, choices: tuple[str, ...], parent=None
    ) -> None:
        container = parent or self.form
        variable = tk.StringVar()
        self.vars[key] = variable
        ttk.Label(container, text=label).grid(row=row, column=0, sticky="w", padx=(2, 8), pady=3)
        ttk.Combobox(container, textvariable=variable, values=choices, state="readonly", width=31).grid(
            row=row, column=1, sticky="ew", pady=3
        )
        ttk.Label(container, text=hint, foreground="#666666").grid(
            row=row, column=2, sticky="w", padx=(8, 2), pady=3
        )

    def open_file(self) -> None:
        selected = filedialog.askopenfilename(
            title="Open CRKG",
            filetypes=(
                ("CRKG files", "*.crkg"),
                ("RKG / CRKG files", "*.rkg"),
                ("All files", "*.*"),
            ),
        )
        if not selected:
            return
        try:
            data = Path(selected).read_bytes()
            _base_length, payload, version = parse_crkg(data)
            self._load_fields(data, payload, version)
        except (OSError, ValueError, struct.error) as error:
            messagebox.showerror("Could not open CRKG", str(error), parent=self.root)
            return
        self.path = Path(selected)
        self.data = data
        self.payload = payload
        self.version = version
        self.version_label.set(f"Footer version: {version}  |  {len(payload)} payload bytes")
        self.status.set(f"Loaded: {self.path.name}")
        self.root.title(f"CRKG Editor — {self.path.name}")

    def _load_fields(self, data: bytes, payload: bytes, version: int) -> None:
        length = len(payload)

        def get(offset: int, size: int = 1) -> bytes:
            return payload[field_slice(length, offset, size)]

        finish = int.from_bytes(data[0x04:0x07], "big")
        self.vars["rkg_minutes"].set(str(finish >> 17))
        self.vars["rkg_seconds"].set(str((finish >> 10) & 0x7F))
        self.vars["rkg_milliseconds"].set(str(finish & 0x3FF))
        self.vars["rkg_track"].set(str(data[0x07] >> 2))
        self.vars["rkg_vehicle"].set(str(data[0x08] >> 2))
        self.vars["rkg_character"].set(str(((data[0x08] & 0x03) << 4) | (data[0x09] >> 4)))
        year = 2000 + (((data[0x09] & 0x0F) << 3) | (data[0x0A] >> 5))
        month = (data[0x0A] >> 1) & 0x0F
        day = ((data[0x0A] & 0x01) << 4) | (data[0x0B] >> 4)
        try:
            self.vars["rkg_date"].set(date(year, month, day).isoformat())
        except ValueError:
            self.vars["rkg_date"].set(f"{year:04d}-{month:02d}-{day:02d} (invalid)")
        self.vars["rkg_controller"].set(str(data[0x0B] & 0x0F))
        ghost_type = ((data[0x0C] & 0x01) << 6) | (data[0x0D] >> 2)
        self.vars["rkg_ghost_type"].set(str(ghost_type))
        self.vars["rkg_drift"].set("Automatic" if data[0x0D] & 0x02 else "Manual")
        self.vars["rkg_country"].set(str(data[0x34]))
        self.vars["rkg_state"].set(str(data[0x35]))
        self.vars["rkg_location"].set(f"0x{int.from_bytes(data[0x36:0x38], 'big'):04X}")
        self.vars["rkg_lap_count"].set(str(min(data[0x10], 5)))
        for i in range(5):
            packed = int.from_bytes(data[0x11 + i * 3:0x14 + i * 3], "big")
            minutes, seconds, milliseconds = packed >> 17, (packed >> 10) & 0x7F, packed & 0x3FF
            self.vars[f"rkg_lap{i}"].set(f"{minutes:02d}:{seconds:02d}.{milliseconds:03d}")
        mii_data = data[0x3C:0x86]
        self.vars["mii_data"].set(mii_data.hex().upper())
        self.vars["mii_name"].set(
            mii_data[2:22].decode("utf-16-be", errors="replace").split("\x00", 1)[0]
        )
        self.vars["mii_creator"].set(
            mii_data[54:74].decode("utf-16-be", errors="replace").split("\x00", 1)[0]
        )
        mii_id = int.from_bytes(mii_data[24:28], "big")
        created_at = datetime(2006, 1, 1, tzinfo=timezone.utc) + timedelta(
            seconds=(mii_id & 0x1FFFFFFF) * 4
        )
        self.vars["mii_created"].set(created_at.strftime("%Y-%m-%d %H:%M:%S"))
        if not (mii_id & 0x80000000):
            mii_type = "Special"
        elif mii_id & 0x40000000:
            mii_type = "Foreign"
        else:
            mii_type = "Normal"
        self.vars["mii_type"].set(mii_type)
        mii_attributes = int.from_bytes(mii_data[0:2], "big")
        self.vars["mii_gender"].set("Female" if mii_attributes & 0x4000 else "Male")
        self.vars["mii_month"].set(str((mii_attributes >> 10) & 0x0F))
        self.vars["mii_day"].set(str((mii_attributes >> 5) & 0x1F))
        self.vars["mii_color"].set(str((mii_attributes >> 1) & 0x0F))
        self.vars["mii_favorite"].set("Yes" if mii_attributes & 1 else "No")

        for key, offset in (("category", 0x09), ("shortcut", 0x0B)):
            self.vars[key].set(str(get(offset)[0]))
        for i, offset in enumerate((0x0C, 0x0D, 0x0E)):
            self.vars[f"mushroom{i}"].set(str(get(offset)[0]))
        self.vars["region"].set(get(0x60).decode("ascii", errors="replace"))
        self.vars["core"].set(get(0x64, 4).hex().upper())
        self.vars["player"].set(get(0x6C, 8).hex().upper())
        self.vars["sha1"].set(get(0x74, 20).hex().upper())

        flag_byte, flag_byte_0f = get(0x0A)[0], get(0x0F)[0]
        for name, (offset, bit, minimum) in FLAG_SPECS.items():
            active = flag_byte if offset == 0x0A else flag_byte_0f
            self.flag_vars[name].set(version >= minimum and bool(active & (1 << bit)))
        split_data = get(0x62, 2)
        for i, variable in enumerate(self.split_vars):
            if version < 2:
                variable.set(False)
            elif i < 2:
                variable.set(bool(split_data[1] & (1 << (6 + i))))
            else:
                variable.set(bool(split_data[0] & (1 << (i - 2))))

        for key, offset in (("pause", 0x10), ("start", 0x18), ("end", 0x20)):
            self.vars[key].set(str(int.from_bytes(get(offset, 8), "big")))
        for i in range(10):
            number = struct.unpack(">f", get(0x28 + i * 4, 4))[0]
            self.vars[f"lap{i}"].set(format(number, ".9g"))
        finish = struct.unpack(">f", get(0x68, 4))[0]
        self.vars["finish"].set(format(finish, ".9g"))
        for i, (name, (offset, size, minimum)) in enumerate(OPAQUE_FIELDS.items(), start=1):
            if version < minimum:
                self.vars[f"opaque{i}"].set("")
                continue
            value = get(offset, size)
            if name.startswith("Padding bits at 0x0F"):
                value = bytes((value[0] & 0xE0,))
            elif name.startswith("Padding at 0x61"):
                value = bytes((value[0] & 0x3F, value[1]))
            self.vars[f"opaque{i}"].set(value.hex().upper())

    @staticmethod
    def _integer(text: str, label: str, maximum: int) -> int:
        stripped = text.strip()
        try:
            value = int(stripped, 0)
        except ValueError as error:
            try:
                value = int(stripped, 10)
            except ValueError:
                raise ValueError(
                    f"{label} must be an integer (decimal or 0x-prefixed hex)."
                ) from error
        if not 0 <= value <= maximum:
            raise ValueError(f"{label} must be between 0 and {maximum}.")
        return value

    @staticmethod
    def _hex(text: str, size: int, label: str) -> bytes:
        compact = "".join(text.split())
        try:
            value = bytes.fromhex(compact)
        except ValueError as error:
            raise ValueError(f"{label} must contain hexadecimal characters only.") from error
        if len(value) != size:
            raise ValueError(f"{label} must be exactly {size * 2} hexadecimal characters.")
        return value

    def _edited_payload(self) -> bytes:
        if self.payload is None:
            raise ValueError("Open a CRKG file first.")
        payload = bytearray(self.payload)
        length = len(payload)

        def put(offset: int, value: bytes) -> None:
            payload[field_slice(length, offset, len(value))] = value

        put(0x09, bytes((self._integer(self.vars["category"].get(), "Category", 0xFF),)))
        put(0x0B, bytes((self._integer(self.vars["shortcut"].get(), "Shortcut definition", 0xFF),)))
        for i, offset in enumerate((0x0C, 0x0D, 0x0E)):
            lap = self._integer(self.vars[f"mushroom{i}"].get(), f"Mushroom {i + 1} lap", 5)
            put(offset, bytes((lap,)))
        region = self.vars["region"].get().strip().upper()
        if region not in {"J", "E", "P"}:
            raise ValueError("Disc region must be J, E, or P.")
        put(0x60, region.encode("ascii"))
        put(0x64, self._hex(self.vars["core"].get(), 4, "CTGP CORE version"))
        put(0x6C, self._hex(self.vars["player"].get(), 8, "Player ID"))
        put(0x74, self._hex(self.vars["sha1"].get(), 20, "Track SHA1"))

        for name, (offset, bit, minimum) in FLAG_SPECS.items():
            if self.version < minimum:
                continue
            target = field_slice(length, offset)
            current = payload[target][0]
            mask = 1 << bit
            if self.flag_vars[name].get():
                current |= mask
            else:
                current &= ~mask
            payload[target] = bytes((current,))

        if self.version >= 2:
            split_slice = field_slice(length, 0x62, 2)
            split_data = bytearray(payload[split_slice])
            for i, variable in enumerate(self.split_vars):
                if i < 2:
                    byte_index, bit = 1, 6 + i
                else:
                    byte_index, bit = 0, i - 2
                mask = 1 << bit
                if variable.get():
                    split_data[byte_index] |= mask
                else:
                    split_data[byte_index] &= ~mask
            payload[split_slice] = split_data

        for key, offset in (("pause", 0x10), ("start", 0x18), ("end", 0x20)):
            value = self._integer(self.vars[key].get(), key.capitalize(), 0xFFFFFFFFFFFFFFFF)
            put(offset, value.to_bytes(8, "big"))
        for i in range(10):
            label = f"Lap {i + 1} difference"
            try:
                value = float(self.vars[f"lap{i}"].get())
                if not math.isfinite(value):
                    raise ValueError
                encoded = struct.pack(">f", value)
            except (ValueError, OverflowError, struct.error) as error:
                raise ValueError(f"{label} must be a finite 32-bit floating-point value.") from error
            put(0x28 + i * 4, encoded)
        try:
            finish = float(self.vars["finish"].get())
            if not math.isfinite(finish):
                raise ValueError
            put(0x68, struct.pack(">f", finish))
        except (ValueError, OverflowError, struct.error) as error:
            raise ValueError("Finish difference must be a finite 32-bit floating-point value.") from error

        for i, (name, (offset, size, minimum)) in enumerate(OPAQUE_FIELDS.items(), start=1):
            if self.version < minimum:
                continue
            value = self._hex(self.vars[f"opaque{i}"].get(), size, name)
            target = field_slice(length, offset, size)
            if name.startswith("Padding bits at 0x0F"):
                payload[target] = bytes(((payload[target][0] & 0x1F) | (value[0] & 0xE0),))
            elif name.startswith("Padding at 0x61"):
                payload[target] = bytes(((payload[target][0] & 0xC0) | (value[0] & 0x3F), value[1]))
            else:
                payload[target] = value
        return bytes(payload)

    def _edited_rkg_base(self) -> bytes:
        if self.data is None:
            raise ValueError("Open a CRKG file first.")
        base_length = rkg_base_length(self.data)
        base = bytearray(self.data[:base_length])

        minutes = self._integer(self.vars["rkg_minutes"].get(), "Finish minutes", 0x7F)
        seconds = self._integer(self.vars["rkg_seconds"].get(), "Finish seconds", 59)
        milliseconds = self._integer(
            self.vars["rkg_milliseconds"].get(), "Finish milliseconds", 999
        )
        packed_time = (minutes << 17) | (seconds << 10) | milliseconds
        base[0x04:0x07] = packed_time.to_bytes(3, "big")

        track_id = self._integer(self.vars["rkg_track"].get(), "Track slot ID", 0x3F)
        base[0x07] = (track_id << 2) | (base[0x07] & 0x03)
        vehicle_id = self._integer(self.vars["rkg_vehicle"].get(), "Vehicle ID", 0x3F)
        character_id = self._integer(self.vars["rkg_character"].get(), "Character ID", 0x3F)
        base[0x08] = (vehicle_id << 2) | ((character_id >> 4) & 0x03)
        base[0x09] = ((character_id & 0x0F) << 4) | (base[0x09] & 0x0F)

        try:
            recording_date = date.fromisoformat(self.vars["rkg_date"].get().strip())
        except ValueError as error:
            raise ValueError("Recording date must be a valid YYYY-MM-DD date.") from error
        year_offset = recording_date.year - 2000
        if not 0 <= year_offset <= 0x7F:
            raise ValueError("RKG date year must be from 2000 through 2127.")
        # Preserve unrelated bits in packed date bytes while replacing year/month/day.
        base[0x09] = (base[0x09] & 0xF0) | (year_offset >> 3)
        base[0x0A] = (
            ((year_offset & 0x07) << 5)
            | (recording_date.month << 1)
            | ((recording_date.day >> 4) & 0x01)
        )
        base[0x0B] = ((recording_date.day & 0x0F) << 4) | (base[0x0B] & 0x0F)
        controller_id = self._integer(self.vars["rkg_controller"].get(), "Controller ID", 0x0F)
        base[0x0B] = (base[0x0B] & 0xF0) | controller_id
        ghost_type = self._integer(self.vars["rkg_ghost_type"].get(), "Ghost type ID", 0x7F)
        base[0x0C] = (base[0x0C] & 0xFE) | ((ghost_type >> 6) & 0x01)
        base[0x0D] = (base[0x0D] & 0x03) | ((ghost_type & 0x3F) << 2)
        drift = self.vars["rkg_drift"].get()
        if drift not in {"Manual", "Automatic"}:
            raise ValueError("Drift type must be Manual or Automatic.")
        if drift == "Automatic":
            base[0x0D] |= 0x02
        else:
            base[0x0D] &= ~0x02
        base[0x34] = self._integer(self.vars["rkg_country"].get(), "Country code", 0xFF)
        base[0x35] = self._integer(self.vars["rkg_state"].get(), "State/province code", 0xFF)
        location_code = self._integer(self.vars["rkg_location"].get(), "Location code", 0xFFFF)
        base[0x36:0x38] = location_code.to_bytes(2, "big")

        lap_count = self._integer(self.vars["rkg_lap_count"].get(), "Lap count", 5)
        base[0x10] = lap_count
        for i in range(5):
            text = self.vars[f"rkg_lap{i}"].get().strip()
            try:
                minutes_text, remainder = text.split(":", 1)
                seconds_text, milliseconds_text = remainder.split(".", 1)
                lap_minutes = int(minutes_text)
                lap_seconds = int(seconds_text)
                lap_milliseconds = int(milliseconds_text)
            except ValueError as error:
                raise ValueError(f"Lap {i + 1} split must use MM:SS.mmm format.") from error
            if not (0 <= lap_minutes <= 0x7F and 0 <= lap_seconds <= 59 and 0 <= lap_milliseconds <= 999):
                raise ValueError(f"Lap {i + 1} split is outside the packed time range.")
            packed_lap = (lap_minutes << 17) | (lap_seconds << 10) | lap_milliseconds
            offset = 0x11 + i * 3
            base[offset:offset + 3] = packed_lap.to_bytes(3, "big")

        mii_data = bytearray(self._hex(self.vars["mii_data"].get(), 74, "Raw Mii data"))
        name = self.vars["mii_name"].get()
        current_mii_name = mii_data[2:22].decode("utf-16-be", errors="replace").split("\x00", 1)[0]
        # Do not normalize the stored Mii name bytes during an unrelated edit.
        # Some Mii blocks contain non-canonical bytes after the displayed name.
        if name != current_mii_name:
            if len(name) > 10:
                raise ValueError("Mii name must be no more than 10 characters.")
            try:
                encoded_name = name.encode("utf-16-be")
            except UnicodeEncodeError as error:
                raise ValueError("Mii name contains unsupported characters.") from error
            if len(encoded_name) > 20:
                raise ValueError("Mii name must fit in the 20-byte Mii name field.")
            mii_data[2:22] = encoded_name.ljust(20, b"\x00")

        creator = self.vars["mii_creator"].get()
        current_creator = mii_data[54:74].decode("utf-16-be", errors="replace").split("\x00", 1)[0]
        if creator != current_creator:
            if len(creator) > 10:
                raise ValueError("Mii creator name must be no more than 10 characters.")
            try:
                encoded_creator = creator.encode("utf-16-be")
            except UnicodeEncodeError as error:
                raise ValueError("Mii creator name contains unsupported characters.") from error
            mii_data[54:74] = encoded_creator.ljust(20, b"\x00")

        created_text = self.vars["mii_created"].get().strip()
        try:
            created_datetime = datetime.strptime(
                created_text, "%Y-%m-%d %H:%M:%S"
            ).replace(tzinfo=timezone.utc)
        except ValueError as error:
            raise ValueError("Mii creation timestamp must use YYYY-MM-DD HH:MM:SS (UTC).") from error
        mii_epoch = datetime(2006, 1, 1, tzinfo=timezone.utc)
        created_seconds = int((created_datetime - mii_epoch).total_seconds())
        if created_seconds < 0 or created_seconds > 0x1FFFFFFF * 4:
            raise ValueError("Mii creation timestamp is outside the supported 2006–2074 range.")
        if created_seconds % 4:
            raise ValueError("Mii creation timestamp must be on a 4-second boundary.")
        mii_id = int.from_bytes(mii_data[24:28], "big")
        mii_id = (mii_id & 0xE0000000) | (created_seconds // 4)
        mii_type = self.vars["mii_type"].get()
        type_flags = {"Normal": 0x80000000, "Special": 0x00000000, "Foreign": 0xC0000000}
        if mii_type not in type_flags:
            raise ValueError("Mii type must be Normal, Special, or Foreign.")
        mii_id = (mii_id & 0x3FFFFFFF) | type_flags[mii_type] | (mii_id & 0x20000000)
        mii_data[24:28] = mii_id.to_bytes(4, "big")

        attributes = int.from_bytes(mii_data[0:2], "big")
        gender = self.vars["mii_gender"].get()
        if gender not in {"Male", "Female"}:
            raise ValueError("Mii gender must be Male or Female.")
        if gender == "Female":
            attributes |= 0x4000
        else:
            attributes &= ~0x4000
        birth_month = self._integer(self.vars["mii_month"].get(), "Mii birthday month", 12)
        birth_day = self._integer(self.vars["mii_day"].get(), "Mii birthday day", 31)
        if (birth_month == 0) != (birth_day == 0):
            raise ValueError("Set both Mii birthday month and day, or set both to 0 for unset.")
        if birth_month:
            try:
                date(2000, birth_month, birth_day)
            except ValueError as error:
                raise ValueError("Mii birthday is not a valid calendar date.") from error
        attributes = (attributes & ~0x3FE0) | (birth_month << 10) | (birth_day << 5)
        favorite_color = self._integer(self.vars["mii_color"].get(), "Mii favorite color", 0x0F)
        attributes = (attributes & ~0x001E) | (favorite_color << 1)
        favorite = self.vars["mii_favorite"].get()
        if favorite not in {"Yes", "No"}:
            raise ValueError("Mii favorite status must be Yes or No.")
        if favorite == "Yes":
            attributes |= 1
        else:
            attributes &= ~1
        mii_data[0:2] = attributes.to_bytes(2, "big")
        base[0x3C:0x86] = mii_data
        base[0x86:0x88] = binascii.crc_hqx(mii_data, 0).to_bytes(2, "big")

        crc_offset = base_length - 4
        base[crc_offset:crc_offset + 4] = (
            zlib.crc32(base[:crc_offset]) & 0xFFFFFFFF
        ).to_bytes(4, "big")
        return bytes(base)

    def save_as(self) -> None:
        if self.path is None or self.payload is None:
            messagebox.showinfo("No CRKG loaded", "Open a CRKG file first.", parent=self.root)
            return
        destination = filedialog.asksaveasfilename(
            title="Save edited CRKG",
            initialdir=str(self.path.parent),
            initialfile=self.path.name,
            defaultextension=".rkg",
            filetypes=(
                ("CRKG files", "*.crkg"),
                ("RKG / CRKG files", "*.rkg"),
                ("All files", "*.*"),
            ),
        )
        if not destination:
            return
        try:
            base = self._edited_rkg_base()
            new_payload = self._edited_payload()
            # Rebuild the footer framing and refresh both base and outer CRCs.
            stored_length = len(new_payload) + 8
            content = base + new_payload + struct.pack(">I", stored_length) + CKGD_MAGIC
            result = content + struct.pack(">I", zlib.crc32(content) & 0xFFFFFFFF)
            Path(destination).write_bytes(result)
            self.path = Path(destination)
            self.data = result
            self.payload = new_payload
            self.status.set(f"Saved: {self.path.name}")
            self.root.title(f"CRKG Editor — {self.path.name}")
            messagebox.showinfo("CRKG saved", f"Saved edited CRKG to:\n{self.path}", parent=self.root)
        except (OSError, ValueError, struct.error) as error:
            messagebox.showerror("Could not save CRKG", str(error), parent=self.root)

    def batch_edit_folder(self) -> None:
        """Change only the CKGD player ID in every CRKG in a selected folder."""
        if self.data is None or self.payload is None:
            messagebox.showinfo(
                "Load a CRKG first",
                "Open a representative CRKG and enter the player ID to apply in its Player ID field.",
                parent=self.root,
            )
            return

        try:
            player_id = self._hex(self.vars["player"].get(), 8, "Player ID")
        except ValueError as error:
            messagebox.showerror("Invalid player ID", str(error), parent=self.root)
            return

        source_folder = filedialog.askdirectory(title="Choose folder containing CRKG files")
        if not source_folder:
            return
        output_folder = filedialog.askdirectory(title="Choose a separate output folder")
        if not output_folder:
            return

        source_dir = Path(source_folder).resolve()
        output_dir = Path(output_folder).resolve()
        if source_dir == output_dir:
            messagebox.showerror(
                "Choose a separate output folder",
                "Batch edits are written to a separate folder so the originals remain unchanged.",
                parent=self.root,
            )
            return

        source_files = sorted(
            path for path in (*source_dir.glob("*.rkg"), *source_dir.glob("*.crkg"))
            if path.is_file()
        )
        if not source_files:
            messagebox.showinfo(
                "No CRKG files found", "The selected folder contains no .rkg or .crkg files.",
                parent=self.root,
            )
            return
        if not output_dir.is_dir():
            messagebox.showerror(
                "Output folder unavailable", "Choose an existing output folder.", parent=self.root
            )
            return

        overwrite_targets = [output_dir / source.name for source in source_files]
        existing_targets = [target for target in overwrite_targets if target.exists()]
        if existing_targets:
            messagebox.showerror(
                "Output files already exist",
                f"{len(existing_targets)} output file(s) already exist. Choose an empty output folder to avoid overwriting them.",
                parent=self.root,
            )
            return

        original_data = self.data
        original_payload = self.payload
        original_version = self.version
        original_path = self.path
        created = 0
        failures: list[str] = []
        for index, source_path in enumerate(source_files, start=1):
            self.status.set(f"Batch editing {index}/{len(source_files)}: {source_path.name}")
            self.root.update_idletasks()
            try:
                source_data = source_path.read_bytes()
                base_length, source_payload, _source_version = parse_crkg(source_data)
                edited_payload = bytearray(source_payload)
                edited_payload[field_slice(len(edited_payload), 0x6C, 8)] = player_id
                # Preserve all original bytes except the player ID field and
                # the required outer CRKG CRC.
                content = (
                    source_data[:base_length]
                    + bytes(edited_payload)
                    + source_data[base_length + len(source_payload):-4]
                )
                result = content + struct.pack(">I", zlib.crc32(content) & 0xFFFFFFFF)
                parse_crkg(result)
                (output_dir / source_path.name).write_bytes(result)
                created += 1
            except (OSError, ValueError, struct.error) as error:
                failures.append(f"{source_path.name}: {error}")

        self.data = original_data
        self.payload = original_payload
        self.version = original_version
        self.path = original_path
        self.status.set(f"Batch edit complete: {created}/{len(source_files)} written.")
        if failures:
            details = "\n".join(failures[:12])
            if len(failures) > 12:
                details += f"\n…and {len(failures) - 12} more."
            messagebox.showwarning(
                "Batch edit finished",
                f"Changed only the player ID in {created} of {len(source_files)} CRKG files.\n"
                f"Output: {output_dir}\n\n"
                f"Skipped/failed ({len(failures)}):\n{details}",
                parent=self.root,
            )
        else:
            messagebox.showinfo(
                "Batch edit complete",
                f"Changed only the player ID in {created} CRKG file(s).\n\nOutput: {output_dir}",
                parent=self.root,
            )


def main() -> None:
    root = tk.Tk()
    CrkgEditor(root)
    root.mainloop()


if __name__ == "__main__":
    main()
