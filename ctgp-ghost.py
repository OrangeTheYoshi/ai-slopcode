#!/usr/bin/env python3
"""Add a fully editable CTGP CKGD footer to a normal Mario Kart Wii RKG ghost.

The GUI supports local or date-matched Chadsoft CRKG templates, manual header
fields, and template-based timing generation. Mushroom-use laps come from the
source RKG inputs unless overridden; the player ID is stable per Mii unless
the user supplies an override. Output filenames include the source Mii name.
"""
from __future__ import annotations

import hashlib
import json
import math
import random
import re
import struct
import threading
import time
import zlib
from datetime import date, datetime
from pathlib import Path
from typing import Callable
import tkinter as tk
from tkinter import filedialog, messagebox, ttk
from urllib.error import HTTPError, URLError
from urllib.parse import urljoin, urlparse
from urllib.request import Request, urlopen

RKG_HEADER_SIZE = 0x88
RKG_INPUT_CAPACITY = 0x2774
CKGD_MAGIC = b"CKGD"
SUPPORTED_VERSIONS = (1, 2, 3, 5, 6, 7)
RTC_TICKS_PER_SECOND = 60_750_000
RTC_TICKS_PER_MILLISECOND = RTC_TICKS_PER_SECOND // 1000
RTC_TICKS_PER_DAY = RTC_TICKS_PER_SECOND * 24 * 60 * 60
RTC_EPOCH = date(2000, 1, 1)
CHADSOFT_ORIGIN = "https://chadsoft.co.uk"
MAX_LEADERBOARD_JSON_BYTES = 64 * 1024 * 1024
MAX_GHOST_DOWNLOAD_BYTES = 1024 * 1024
MAX_NETWORK_ATTEMPTS = 6
MAX_GHOST_CANDIDATES = 10
CHADSOFT_LEADERBOARDS_INDEX = f"{CHADSOFT_ORIGIN}/time-trials/leaderboards.json"
_CHADSOFT_LEADERBOARDS_CACHE: list[dict[str, object]] | None = None
ProgressCallback = Callable[[str, float | None], None]

NINTENDO_TRACKS = {
    # Keys are RKG special slot IDs (the IDs shown alongside the cup.track links).
    0x00: "Wii Mario Circuit", 0x01: "Wii Moo Moo Meadows",
    0x02: "Wii Mushroom Gorge", 0x03: "Wii Grumble Volcano",
    0x04: "Wii Toad's Factory", 0x05: "Wii Coconut Mall",
    0x06: "Wii DK Summit", 0x07: "Wii Wario's Gold Mine",
    0x08: "Wii Luigi Circuit", 0x09: "Wii Daisy Circuit",
    0x0A: "Wii Moonview Highway", 0x0B: "Wii Maple Treeway",
    0x0C: "Wii Bowser's Castle", 0x0D: "Wii Rainbow Road",
    0x0E: "Wii Dry Dry Ruins", 0x0F: "Wii Koopa Cape",
    0x10: "GCN Peach Beach", 0x11: "GCN Mario Circuit",
    0x12: "GCN Waluigi Stadium", 0x13: "GCN DK Mountain",
    0x14: "DS Yoshi Falls", 0x15: "DS Desert Hills",
    0x16: "DS Peach Gardens", 0x17: "DS Delfino Square",
    0x18: "SNES Mario Circuit 3", 0x19: "SNES Ghost Valley 2",
    0x1A: "N64 Mario Raceway", 0x1B: "N64 Sherbet Land",
    0x1C: "N64 Bowser's Castle", 0x1D: "N64 DK's Jungle Parkway",
    0x1E: "GBA Bowser Castle 3", 0x1F: "GBA Shy Guy Beach",
    0x20: "Wii Delfino Pier", 0x21: "Wii Block Plaza",
    0x22: "Wii Chain Chomp Wheel", 0x23: "Wii Funky Stadium",
    0x24: "Wii Thwomp Desert", 0x25: "GCN Cookie Land",
    0x26: "DS Twilight House", 0x27: "SNES Battle Course 4",
    0x28: "GBA Battle Course 3", 0x29: "N64 Skyscraper",
    0x36: "Galaxy Colosseum",
}

CATEGORY_OPTIONS = {
    "Normal / Shortcut (150cc) [00]": 0x00,
    "Glitch (150cc) [01]": 0x01,
    "No Shortcut (150cc) [02]": 0x02,
    "TAS Normal / Shortcut (150cc) [03]": 0x03,
    "TAS Glitch (150cc) [13]": 0x13,
    "TAS No Shortcut (150cc) [23]": 0x23,
    "Normal / Shortcut (200cc) [04]": 0x04,
    "Glitch (200cc) [05]": 0x05,
    "No Shortcut (200cc) [06]": 0x06,
    "TAS Normal / Shortcut (200cc) [07]": 0x07,
    "TAS Glitch (200cc) [17]": 0x17,
    "TAS No Shortcut (200cc) [27]": 0x27,
}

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
    "My Stuff enabled": (0x0F, 3, 3),
    "My Stuff used": (0x0F, 2, 3),
    "Anti-TAS deliberately disabled": (0x0F, 4, 7),
}
DISC_REGION_CODES = {
    "NTSC-J (RMCJ01)": "J",
    "NTSC-U (RMCE01)": "E",
    "PAL (RMCP01)": "P",
}
COUNTRY_DISC_REGIONS = {
    # Wii Extended Regions v1.2 IDs, grouped by the MKW disc market serving
    # that country/territory. CTGP has no supported NTSC-K (Korea) disc code.
    **{country_code: "J" for country_code in (
        1, 128, 129, 130, 131, 132, 133, 134, 135,
        137, 138, 139, 140, 141, 142, 143, 144, 145,
        152, 153, 154, 155, 156, 160,
    )},
    **{country_code: "E" for country_code in (
        *range(8, 53),  # Anguilla through Venezuela
        149, 150, 151, 186, 223, 238, 241, 243, 253,  # Americas/US-associated territories
    )},
    **{country_code: "P" for country_code in (
        3, 4, 5, 6, 7,  # Caribbean Netherlands, Falklands, Scotland, Wales, Sint Maarten
        *range(53, 128),  # Caucasus, Europe, Africa, and North Atlantic territories
        146, 147, 148,  # Cook Islands, Niue, Norfolk Island
        *range(157, 160),  # French territories
        *range(161, 186), 187,  # Central Asia, Middle East, Mediterranean, French Polynesia
        *range(188, 223),  # African/PAL-market territories
        *range(224, 238),  # Eastern/Southern Africa and Antarctic territories
        239, 240, 242, 244, 245, 246, 247, 248, 249, 250, 251, 252, 254,
        # Pacific PAL-market countries/islands and Greenland
    )},
}
OPAQUE_CKGD_FIELDS = {
    "Padding/unused bits at 0x0F (1 byte)": (0x0F, 1, 1),
    "Padding at 0x61 (14 bits; split flags edited separately)": (0x61, 2, 1),
    "Security data at 0x50 (12 bytes, v5+)": (0x50, 12, 5),
    "Security data at 0x5C (5 bytes, v3+)": (0x5C, 5, 3),
    "Reserved security data at 0x88 (72 bytes)": (0x88, 72, 1),
    "Anti-TAS security data at 0xD0 (10 bytes, v7+)": (0xD0, 10, 7),
    "Unused field at 0xDA (6 bytes, v7+)": (0xDA, 6, 7),
}


def align4(value: int) -> int:
    return (value + 3) & ~3


def decompress_yaz(data: bytes, expected_length: int) -> bytes:
    """Decompress the YAZ1/YAZ0 stream used by compressed RKG inputs."""
    if len(data) < 16 or data[:4] not in (b"Yaz0", b"Yaz1"):
        raise ValueError("Compressed RKG input is missing a valid YAZ0/YAZ1 header.")
    declared_length = int.from_bytes(data[4:8], "big")
    if declared_length != expected_length:
        raise ValueError(
            f"YAZ input declares {declared_length} decompressed bytes, "
            f"but the RKG header declares {expected_length}."
        )

    output = bytearray()
    source = 16
    while len(output) < declared_length:
        if source >= len(data):
            raise ValueError("Compressed RKG input ended before decompression completed.")
        control = data[source]
        source += 1
        for bit in range(7, -1, -1):
            if len(output) >= declared_length:
                break
            if control & (1 << bit):
                if source >= len(data):
                    raise ValueError("Compressed RKG input ended inside a literal.")
                output.append(data[source])
                source += 1
                continue

            if source + 1 >= len(data):
                raise ValueError("Compressed RKG input ended inside a back-reference.")
            first, second = data[source], data[source + 1]
            source += 2
            distance = ((first & 0x0F) << 8) | second
            count = first >> 4
            if count == 0:
                if source >= len(data):
                    raise ValueError("Compressed RKG input ended inside a long back-reference.")
                count = data[source] + 0x12
                source += 1
            else:
                count += 2
            copy_from = len(output) - distance - 1
            if copy_from < 0:
                raise ValueError("Compressed RKG input contains an invalid back-reference.")
            for _ in range(min(count, declared_length - len(output))):
                output.append(output[copy_from])
                copy_from += 1
    return bytes(output)


def rkg_input_data(data: bytes) -> bytes:
    """Return the unpadded controller input stream from an RKG file."""
    rkg_base_length(data)
    input_length = int.from_bytes(data[0x0E:0x10], "big")
    if data[0x0C] & 0x08:
        compressed_length = int.from_bytes(data[0x88:0x8C], "big")
        yaz_data = data[0x8C:0x8C + compressed_length]
        return decompress_yaz(yaz_data, input_length)
    return data[0x88:0x88 + input_length]


def packed_time_ms(data: bytes) -> int:
    """Decode the packed 7-bit minute, 7-bit second, 10-bit millisecond time."""
    packed = int.from_bytes(data, "big")
    minutes = packed >> 17
    seconds = (packed >> 10) & 0x7F
    milliseconds = packed & 0x3FF
    return (minutes * 60 + seconds) * 1000 + milliseconds


def exact_lap_total_ms(
    rkg_data: bytes,
    lap_differences: tuple[float, ...] | list[float],
) -> float:
    """Sum stored RKG lap splits plus the CKGD true-time differences."""
    lap_count = min(rkg_data[0x10], 5, len(lap_differences))
    total = 0.0
    for lap_index in range(lap_count):
        split_offset = 0x11 + lap_index * 3
        total += packed_time_ms(rkg_data[split_offset:split_offset + 3])
        total += lap_differences[lap_index]
    return total


def set_rkg_finish_time(rkg_data: bytes, finish_time_ms: int) -> bytes:
    """Set the rounded RKG finish field and refresh its base CRC-32."""
    if finish_time_ms < 0:
        raise ValueError("Finish time cannot be negative.")
    minutes, remainder = divmod(finish_time_ms, 60_000)
    seconds, milliseconds = divmod(remainder, 1000)
    if minutes > 0x7F or seconds > 0x7F or milliseconds > 0x3FF:
        raise ValueError("Finish time does not fit the packed RKG header fields.")

    updated = bytearray(rkg_data)
    packed = (minutes << 17) | (seconds << 10) | milliseconds
    updated[0x04:0x07] = packed.to_bytes(3, "big")
    crc_offset = rkg_base_length(updated) - 4
    updated[crc_offset:crc_offset + 4] = (
        zlib.crc32(updated[:crc_offset]) & 0xFFFFFFFF
    ).to_bytes(4, "big")
    return bytes(updated)


def rkg_recording_date(data: bytes) -> date:
    """Decode the packed year/month/day from the RKG header."""
    byte_09, byte_0a, byte_0b = data[0x09:0x0C]
    # Bit offsets use the RKG header's MSB-first notation: year begins at
    # 0x09.4, month at 0x0A.3, and day at 0x0A.7.
    year = 2000 + (((byte_09 & 0x0F) << 3) | (byte_0a >> 5))
    month = (byte_0a >> 1) & 0x0F
    day = ((byte_0a & 0x01) << 4) | (byte_0b >> 4)
    try:
        return date(year, month, day)
    except ValueError as error:
        raise ValueError("RKG header contains an invalid recording date.") from error


def rkg_disc_region(data: bytes) -> str | None:
    """Infer CTGP's J/E/P disc region from the RKG country-code byte."""
    if len(data) <= 0x34:
        return None
    country_code = data[0x34]
    if country_code == 0xFF:  # Ghost location sharing was disabled.
        return None
    return COUNTRY_DISC_REGIONS.get(country_code)


def template_has_extended_lap_times(
    template_payload: bytes | None,
    rkg_data: bytes,
) -> bool:
    """Detect whether the template contains extended per-lap timing data."""
    if template_payload is None:
        return False
    # The RKG header contains at most five stored lap splits.
    lap_count = min(rkg_data[0x10], 5)
    if lap_count == 0:
        return False
    for lap_index in range(lap_count):
        offset = 0x28 + lap_index * 4
        value = struct.unpack(
            ">f", template_payload[field_slice(len(template_payload), offset, 4)]
        )[0]
        if math.isfinite(value) and value != 0.0:
            return True
    return False


def template_lap_differences_are_reliable(
    template_payload: bytes | None,
    rkg_data: bytes,
) -> bool:
    """Return whether every active template lap difference is documented-safe."""
    if template_payload is None:
        return False
    lap_count = min(rkg_data[0x10], 5)
    if lap_count == 0:
        return False
    for lap_index in range(lap_count):
        offset = 0x28 + lap_index * 4
        value = struct.unpack(
            ">f", template_payload[field_slice(len(template_payload), offset, 4)]
        )[0]
        # A value below -1 ms makes all exact lap times unreliable per the format.
        if not math.isfinite(value) or not -1.0 <= value <= 0.0:
            return False
    return True


def generate_time_metadata(
    rkg_data: bytes,
    template_payload: bytes | None,
) -> tuple[tuple[float, ...], float, int, int, int]:
    """Randomize valid template lap adjustments and generate matching finish timing."""
    rng = random.SystemRandom()
    lap_differences: list[float] = [0.0] * 10
    lap_count = min(rkg_data[0x10], 5)
    has_template_lap_precision = (
        template_has_extended_lap_times(template_payload, rkg_data)
        and template_lap_differences_are_reliable(template_payload, rkg_data)
    )
    randomized_lap_indices: list[int] = []
    if has_template_lap_precision and template_payload is not None:
        for lap_index in range(lap_count):
            template_difference = struct.unpack(
                ">f",
                template_payload[
                    field_slice(len(template_payload), 0x28 + lap_index * 4, 4)
                ],
            )[0]
            if template_difference != 0.0:
                randomized_lap_indices.append(lap_index)

    if randomized_lap_indices:
        # Randomize every active lap while keeping their combined correction
        # within the usual -1..0 ms finish-difference range. Independent
        # per-lap values could sum below the source RKG finish by multiple ms.
        total_lap_adjustment = rng.uniform(-0.999, -0.001)
        weights = [rng.random() for _ in randomized_lap_indices]
        weight_sum = sum(weights)
        for lap_index, weight in zip(randomized_lap_indices, weights):
            lap_differences[lap_index] = struct.unpack(
                ">f",
                struct.pack(
                    ">f", total_lap_adjustment * weight / weight_sum
                ),
            )[0]
        # Match the finish to the complete sum of the generated exact lap
        # times, including any millisecond rounding difference between the
        # RKG's stored lap splits and stored finish time.
        exact_lap_total = exact_lap_total_ms(rkg_data, lap_differences)
        finish_difference = struct.unpack(
            ">f",
            struct.pack(
                ">f",
                exact_lap_total - packed_time_ms(rkg_data[0x04:0x07]),
            ),
        )[0]
    else:
        # If the template has no valid nonzero lap precision, retain zeroed
        # lap fields and randomize precision only for the final exact time.
        finish_difference = struct.unpack(
            ">f", struct.pack(">f", rng.uniform(-0.999, -0.001))
        )[0]

    finish_duration_ms = packed_time_ms(rkg_data[0x04:0x07]) + finish_difference
    duration_ticks = round(finish_duration_ms * RTC_TICKS_PER_MILLISECOND)
    if duration_ticks < 0 or duration_ticks >= RTC_TICKS_PER_DAY:
        raise ValueError("The generated finish duration cannot fit within the RKG recording date.")

    recording_date = rkg_recording_date(rkg_data)
    days_from_epoch = (recording_date - RTC_EPOCH).days
    latest_start = RTC_TICKS_PER_DAY - duration_ticks
    start_of_day = days_from_epoch * RTC_TICKS_PER_DAY
    start_timestamp = start_of_day + rng.randrange(latest_start + 1)
    end_timestamp = start_timestamp + duration_ticks
    return tuple(lap_differences), finish_difference, 0, start_timestamp, end_timestamp


def rkg_mii_name(rkg_data: bytes) -> str:
    """Read and sanitize the Mii name stored in the RKG header."""
    if len(rkg_data) < 0x56:
        return "Mii"
    name = rkg_data[0x3E:0x56].decode("utf-16-be", errors="replace").split("\x00", 1)[0]
    invalid = '<>:"/\\|?*'
    sanitized = "".join("_" if ord(char) < 32 or char in invalid else char for char in name)
    sanitized = sanitized.strip().rstrip(". ")
    if not sanitized or sanitized in (".", ".."):
        return "Mii"
    if sanitized.upper() in {"CON", "PRN", "AUX", "NUL", *(f"COM{i}" for i in range(1, 10)), *(f"LPT{i}" for i in range(1, 10))}:
        sanitized = f"_{sanitized}"
    return sanitized[:80]


def output_filename(rkg_data: bytes, finish_difference: float) -> str:
    """Format the exact finish time and Mii name as MMmSSsfffffff Mii.rkg."""
    exact_ms = packed_time_ms(rkg_data[0x04:0x07]) + finish_difference
    whole_seconds = int(exact_ms // 1000)
    milliseconds_with_fraction = exact_ms - whole_seconds * 1000
    fractional_digits = int(milliseconds_with_fraction * 10_000)
    minutes, seconds = divmod(whole_seconds, 60)
    return f"{minutes:02d}m{seconds:02d}s{fractional_digits:07d} {rkg_mii_name(rkg_data)}.rkg"


def mushroom_usage_from_rkg(
    data: bytes,
    template_payload: bytes | None = None,
) -> tuple[int, int, int]:
    """Infer mushroom-use laps from item-button presses in the RKG inputs."""
    inputs = rkg_input_data(data)
    if len(inputs) < 8:
        raise ValueError("RKG controller input stream is shorter than its 8-byte header.")
    face_count = int.from_bytes(inputs[0:2], "big")
    direction_count = int.from_bytes(inputs[2:4], "big")
    trick_count = int.from_bytes(inputs[4:6], "big")
    face_start = 8
    direction_start = face_start + face_count * 2
    trick_start = direction_start + direction_count * 2
    stream_end = trick_start + trick_count * 2
    if stream_end > len(inputs):
        raise ValueError("RKG input counts exceed the available decompressed input stream.")

    # RKG face-input timelines include the pre-race countdown. Its length is
    # the face-stream duration minus the recorded race duration; align item
    # presses to race frame zero before comparing them with lap boundaries.
    total_face_frames = sum(inputs[face_start + 1:direction_start:2])
    finish_frames = int(packed_time_ms(data[0x04:0x07]) * 60 / 1000 + 0.5)
    prerace_frames = max(0, total_face_frames - finish_frames)

    lap_count = min(data[0x10], 5)
    if lap_count == 0:
        return (0, 0, 0)
    lap_boundaries: list[int] = []
    elapsed_ms = 0
    for lap_index in range(lap_count):
        split_offset = 0x11 + lap_index * 3
        split_ms = packed_time_ms(data[split_offset:split_offset + 3])
        if template_lap_differences_are_reliable(template_payload, data):
            difference = struct.unpack(
                ">f", template_payload[
                    field_slice(len(template_payload), 0x28 + lap_index * 4, 4)
                ]
            )[0]
            split_ms += difference
        if split_ms <= 0:
            break
        elapsed_ms += split_ms
        lap_boundaries.append(int(elapsed_ms * 60 / 1000 + 0.5))
    if not lap_boundaries:
        raise ValueError("RKG has no valid lap split times for determining mushroom-use laps.")

    usage: list[int] = []
    frame = -prerace_frames
    item_was_pressed = False
    for record_offset in range(face_start, direction_start, 2):
        state = inputs[record_offset]
        duration = inputs[record_offset + 1]
        item_is_pressed = bool(state & 0x04)
        if item_is_pressed and not item_was_pressed:
            for lap_index, boundary in enumerate(lap_boundaries, start=1):
                if frame < boundary:
                    usage.append(lap_index)
                    break
        item_was_pressed = item_is_pressed
        frame += duration
        if len(usage) == 3:
            break
    return tuple((usage + [0, 0, 0])[:3])


def stable_player_id(rkg_data: bytes) -> bytes:
    """Make an 8-byte repeatable player ID from the RKG's 74-byte Mii data."""
    if len(rkg_data) < 0x86:
        raise ValueError("RKG is too short to contain its Mii data.")
    return hashlib.sha1(rkg_data[0x3C:0x86]).digest()[:8]


def rkg_base_length(data: bytes) -> int:
    """Return the length through the base RKG CRC, validating basic bounds."""
    if len(data) < RKG_HEADER_SIZE or data[:4] != b"RKGD":
        raise ValueError("The selected file does not begin with RKGD.")

    input_length = int.from_bytes(data[0x0E:0x10], "big")
    if input_length > RKG_INPUT_CAPACITY:
        raise ValueError("The RKG input-data length exceeds the documented maximum.")

    # In this header byte, the compressed flag is bit 3 (0x08).
    compressed = bool(data[0x0C] & 0x08)
    if compressed:
        if len(data) < RKG_HEADER_SIZE + 4:
            raise ValueError("The compressed RKG is missing its input-size field.")
        compressed_length = int.from_bytes(data[RKG_HEADER_SIZE:RKG_HEADER_SIZE + 4], "big")
        if not 4 <= compressed_length <= RKG_INPUT_CAPACITY:
            raise ValueError("The compressed input length is outside the documented range.")
        end = RKG_HEADER_SIZE + 4 + align4(compressed_length) + 4
    else:
        end = RKG_HEADER_SIZE + RKG_INPUT_CAPACITY + 4

    if len(data) < end:
        raise ValueError("The RKG file is truncated; its input data or base CRC is missing.")
    return end


def verify_crc(data: bytes, crc_offset: int, description: str) -> None:
    expected = int.from_bytes(data[crc_offset:crc_offset + 4], "big")
    actual = zlib.crc32(data[:crc_offset]) & 0xFFFFFFFF
    if actual != expected:
        raise ValueError(
            f"{description} CRC-32 mismatch (stored {expected:08X}, calculated {actual:08X})."
        )


def _leaderboard_candidate_records(value: object) -> list[tuple[str, date | None]]:
    """Collect ghost download URLs and optional upload dates from leaderboard JSON."""
    records: list[tuple[str, date | None]] = []
    if isinstance(value, dict):
        href = value.get("href")
        date_text = value.get("dateSet")
        ghost_date = None
        if isinstance(date_text, str):
            try:
                ghost_date = datetime.fromisoformat(date_text.replace("Z", "+00:00")).date()
            except ValueError:
                pass
        if isinstance(href, str) and href.lower().endswith(".rkg"):
            download_path = href
            if download_path.startswith("/rkgd/"):
                download_path = f"/time-trials{download_path}"
            records.append((urljoin(CHADSOFT_ORIGIN, download_path), ghost_date))

        for key, item in value.items():
            normalized_key = key.lower().replace("_", "").replace("-", "")
            if isinstance(item, str):
                if normalized_key in {"rkg", "rkgurl", "downloadurl", "ghosturl", "ghost", "download", "href"}:
                    if item.lower().split("?", 1)[0].endswith(".rkg"):
                        download_path = item
                        if download_path.startswith("/rkgd/"):
                            download_path = f"/time-trials{download_path}"
                        records.append((urljoin(CHADSOFT_ORIGIN, download_path), ghost_date))
                if normalized_key in {"ghostid", "rkgid", "sha1", "ghostsha1"}:
                    ghost_id = re.sub(r"[^0-9a-fA-F]", "", item)
                    if len(ghost_id) == 40:
                        upper_id = ghost_id.upper()
                        ghost_url = (
                            f"/time-trials/rkgd/{upper_id[:2]}/{upper_id[2:4]}/"
                            f"{upper_id[4:]}.rkg"
                        )
                        records.append((urljoin(CHADSOFT_ORIGIN, ghost_url), ghost_date))
                if normalized_key == "hash":
                    ghost_id = re.sub(r"[^0-9a-fA-F]", "", item)
                    if len(ghost_id) == 40:
                        ghost_url = (
                            f"/time-trials/rkgd/{ghost_id[:2].upper()}/{ghost_id[2:4].upper()}/"
                            f"{ghost_id[4:].upper()}.rkg"
                        )
                        records.append((urljoin(CHADSOFT_ORIGIN, ghost_url), ghost_date))
            else:
                records.extend(_leaderboard_candidate_records(item))
    elif isinstance(value, list):
        for item in value:
            records.extend(_leaderboard_candidate_records(item))
    unique: dict[str, date | None] = {}
    for url, ghost_date in records:
        if url not in unique or (unique[url] is None and ghost_date is not None):
            unique[url] = ghost_date
    return list(unique.items())


def _chadsoft_get(
    url: str,
    max_bytes: int,
    attempts: int = MAX_NETWORK_ATTEMPTS,
    timeout: int = 20,
    progress_callback: ProgressCallback | None = None,
    progress_label: str = "Chadsoft request",
) -> bytes:
    """Fetch bounded Chadsoft content, retrying transient failures with backoff."""
    parsed = urlparse(url)
    if parsed.scheme != "https" or parsed.hostname != "chadsoft.co.uk":
        raise ValueError("Chadsoft downloads must use the official HTTPS host.")
    request = Request(url, headers={"User-Agent": "RKG-CRKG-Injector/1.0"})
    last_error: Exception | None = None
    for attempt in range(attempts):
        if progress_callback is not None:
            progress_callback(f"{progress_label} (attempt {attempt + 1}/{attempts})…", None)
        try:
            with urlopen(request, timeout=timeout) as response:
                final_url = urlparse(response.geturl())
                if final_url.scheme != "https" or final_url.hostname != "chadsoft.co.uk":
                    raise ValueError("Chadsoft redirected to an unexpected host; download canceled.")
                data = response.read(max_bytes + 1)
            if len(data) > max_bytes:
                raise ValueError("Chadsoft response exceeds the download size limit.")
            return data
        except HTTPError as error:
            last_error = error
            if error.code not in (408, 425, 429, 500, 502, 503, 504) or attempt + 1 >= attempts:
                raise
            retry_after = error.headers.get("Retry-After") if error.headers else None
            try:
                delay = min(30.0, max(0.5, float(retry_after))) if retry_after else min(20.0, 2.0 * (2 ** attempt))
            except ValueError:
                delay = min(20.0, 2.0 * (2 ** attempt))
        except (URLError, TimeoutError, ConnectionError, OSError) as error:
            last_error = error
            if attempt + 1 >= attempts:
                raise
            delay = min(20.0, 2.0 * (2 ** attempt))
        if progress_callback is not None:
            progress_callback(
                f"{progress_label} failed; retrying in {delay:.0f}s ({attempt + 2}/{attempts})…",
                None,
            )
        time.sleep(delay + random.uniform(0.0, min(1.0, delay * 0.1)))
    raise ValueError(f"Chadsoft request failed after {attempts} attempts: {last_error}")


def download_random_leaderboard_crkg(
    rkg_data: bytes,
    track_sha1: bytes | None,
    category: int,
    days_back: int = 7,
    progress_callback: ProgressCallback | None = None,
) -> tuple[bytes, str]:
    """Download a random same-category ghost dated today or earlier within range."""
    if track_sha1 is None:
        track_sha1 = resolve_chadsoft_track_sha1(
            rkg_data,
            category,
            progress_callback=progress_callback,
            progress_start=0.0,
            progress_end=0.15,
        )
    if len(track_sha1) != 20:
        raise ValueError("A 20-byte track SHA1 is required to query Chadsoft.")
    if not 0 <= days_back <= 31:
        raise ValueError("Leaderboard date lookback must be from 0 to 31 days.")
    slot_id = rkg_data[0x07] >> 2
    leaderboard_url = (
        f"{CHADSOFT_ORIGIN}/time-trials/leaderboard/{slot_id:02X}/"
        f"{track_sha1.hex().upper()}/{category:02X}.json"
    )
    try:
        if progress_callback is not None:
            progress_callback("Downloading Chadsoft leaderboard…", 0.18)
        leaderboard_bytes = _chadsoft_get(
            leaderboard_url,
            MAX_LEADERBOARD_JSON_BYTES,
            progress_callback=progress_callback,
            progress_label="Chadsoft leaderboard",
        )
        leaderboard = json.loads(leaderboard_bytes.decode("utf-8-sig"))
    except (URLError, TimeoutError, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError(f"Could not retrieve the Chadsoft leaderboard: {error}") from error

    candidate_records = _leaderboard_candidate_records(leaderboard)
    if not candidate_records:
        raise ValueError(
            "The Chadsoft leaderboard response contained no downloadable RKG ghost links."
        )
    rng = random.SystemRandom()
    source_date = rkg_recording_date(rkg_data)
    dated_candidates: dict[int, list[str]] = {}
    unknown_date_candidates: list[str] = []
    for ghost_url, ghost_date in candidate_records:
        if ghost_date is None:
            unknown_date_candidates.append(ghost_url)
            continue
        days_older = (source_date - ghost_date).days
        if 0 <= days_older <= days_back:
            dated_candidates.setdefault(days_older, []).append(ghost_url)
    for days_older in sorted(dated_candidates):
        rng.shuffle(dated_candidates[days_older])
    rng.shuffle(unknown_date_candidates)
    if not dated_candidates and not unknown_date_candidates:
        raise ValueError(
            f"The Chadsoft leaderboard has no ghosts on {source_date.isoformat()} "
            f"or within the previous {days_back} days."
        )

    acceptable: list[tuple[int, bytes, str]] = []
    failures: list[str] = []
    candidates_to_try: list[str] = []
    for days_older in sorted(dated_candidates):
        candidates_to_try.extend(dated_candidates[days_older][:20])
    candidates_to_try.extend(unknown_date_candidates[:10])
    candidates_to_try = candidates_to_try[:MAX_GHOST_CANDIDATES]
    for candidate_index, ghost_url in enumerate(candidates_to_try):
        if progress_callback is not None:
            progress_callback(
                f"Checking Chadsoft ghost {candidate_index + 1}/{len(candidates_to_try)}…",
                0.22 + 0.76 * candidate_index / max(1, len(candidates_to_try)),
            )
        try:
            ghost_data = _chadsoft_get(
                ghost_url,
                MAX_GHOST_DOWNLOAD_BYTES,
                progress_callback=progress_callback,
                progress_label=f"Ghost {candidate_index + 1}/{len(candidates_to_try)} download",
            )
            base_length = rkg_base_length(ghost_data)
            payload, _ = ckgd_payload_from_template(ghost_data)
            ghost_date = rkg_recording_date(ghost_data[:base_length])
            ghost_category = payload[field_slice(len(payload), 0x09)][0]
            if ghost_category != category:
                continue
            days_older = (source_date - ghost_date).days
            if 0 <= days_older <= days_back:
                acceptable.append((days_older, ghost_data, ghost_url))
        except (URLError, TimeoutError, ValueError, IndexError) as error:
            failures.append(str(error))

    if not acceptable:
        details = f" Tried {len(candidates_to_try)} leaderboard ghosts."
        if failures:
            details += f" Last error: {failures[-1]}"
        raise ValueError(
            f"No same-category Chadsoft ghost was found on {source_date.isoformat()} "
            f"or within the previous {days_back} days.{details}"
        )
    best_age = min(candidate[0] for candidate in acceptable)
    nearest = [candidate for candidate in acceptable if candidate[0] == best_age]
    _, ghost_data, selected_url = rng.choice(nearest)
    if progress_callback is not None:
        progress_callback("Matching Chadsoft ghost found.", 1.0)
    return ghost_data, selected_url


def resolve_chadsoft_track_sha1(
    rkg_data: bytes,
    category: int,
    progress_callback: ProgressCallback | None = None,
    progress_start: float = 0.0,
    progress_end: float = 1.0,
) -> bytes:
    """Resolve a Nintendo track's canonical SHA1 from Chadsoft's index."""
    global _CHADSOFT_LEADERBOARDS_CACHE
    slot_id = rkg_data[0x07] >> 2
    if slot_id not in NINTENDO_TRACKS:
        raise ValueError("Automatic Chadsoft SHA1 lookup is only available for Nintendo tracks.")

    if _CHADSOFT_LEADERBOARDS_CACHE is None:
        try:
            if progress_callback is not None:
                progress_callback("Downloading Chadsoft Nintendo SHA1 index…", progress_start)
            data = _chadsoft_get(
                CHADSOFT_LEADERBOARDS_INDEX,
                MAX_LEADERBOARD_JSON_BYTES,
                progress_callback=progress_callback,
                progress_label="Chadsoft Nintendo SHA1 index",
            )
            index = json.loads(data.decode("utf-8-sig"))
        except (URLError, TimeoutError, UnicodeDecodeError, json.JSONDecodeError) as error:
            raise ValueError(f"Could not retrieve Chadsoft's leaderboard index: {error}") from error
        leaderboards = index.get("leaderboards") if isinstance(index, dict) else None
        if not isinstance(leaderboards, list):
            raise ValueError("Chadsoft leaderboard index has an unexpected format.")
        _CHADSOFT_LEADERBOARDS_CACHE = [
            entry for entry in leaderboards if isinstance(entry, dict)
        ]
    elif progress_callback is not None:
        progress_callback("Using cached Chadsoft Nintendo SHA1 index…", progress_end)

    matches = [
        entry
        for entry in _CHADSOFT_LEADERBOARDS_CACHE
        if entry.get("slotId") == slot_id
        and entry.get("defaultTrack") is True
        and isinstance(entry.get("trackId"), str)
        and isinstance(entry.get("authors"), list)
        and "Nintendo" in entry["authors"]
    ]
    if not matches:
        raise ValueError(f"Chadsoft has no canonical Nintendo SHA1 for {NINTENDO_TRACKS[slot_id]}.")

    # The canonical track SHA1 is shared by its category boards; prefer the
    # exact category, then the most-populated canonical board.
    matches.sort(
        key=lambda entry: (
            entry.get("categoryId") == category,
            int(entry.get("ghostCount", 0)),
        ),
        reverse=True,
    )
    try:
        result = bytes.fromhex(matches[0]["trackId"])
        if progress_callback is not None:
            progress_callback(
                f"Chadsoft Nintendo SHA1 found: {result.hex().upper()}",
                progress_end,
            )
        return result
    except (ValueError, TypeError) as error:
        raise ValueError("Chadsoft returned an invalid Nintendo track SHA1.") from error


def ckgd_payload_from_template(data: bytes) -> tuple[bytes, int]:
    """Extract the CKGD payload from a complete CRKG file."""
    if len(data) < 16:
        raise ValueError("The template is too small to contain a CRKG footer.")
    base_length = rkg_base_length(data)
    verify_crc(data, base_length - 4, "Template RKG base")
    verify_crc(data, len(data) - 4, "CRKG file")
    magic_offset = len(data) - 8
    if data[magic_offset:magic_offset + 4] != CKGD_MAGIC:
        raise ValueError("The template does not end with a CKGD footer and file CRC.")

    # Stored length is the full CKGD-relative endpoint (0xD0 / 0xE0).
    # The payload begins at offset 0x08, so its byte size is stored_length - 8.
    stored_length = int.from_bytes(data[magic_offset - 4:magic_offset], "big")
    if stored_length not in (0xD0, 0xE0):
        raise ValueError(f"Unsupported CKGD data length: 0x{stored_length:X}.")
    payload_length = stored_length - 8
    payload_start = magic_offset - 4 - payload_length
    if payload_start != base_length:
        raise ValueError("The CKGD footer does not immediately follow the base RKG CRC.")
    payload = data[payload_start:magic_offset - 4]
    if len(payload) != payload_length:
        raise ValueError("The CKGD footer payload is truncated.")
    version = payload[-1]
    if version not in SUPPORTED_VERSIONS:
        raise ValueError(f"Unsupported or invalid CKGD footer version: {version}.")
    return payload, version


def field_slice(payload_length: int, offset: int, size: int = 1) -> slice:
    """Map a wiki offset (measured backwards from CKGD) into payload bytes."""
    # Payload is immediately before the 4-byte length and 4-byte CKGD marker.
    start = payload_length - (offset + size - 8)
    if start < 0 or start + size > payload_length:
        raise ValueError(f"CKGD field at offset 0x{offset:X} is outside the payload.")
    return slice(start, start + size)


def build_footer(
    version: int,
    category: int,
    shortcut_definition: int,
    track_sha1: bytes,
    mushroom_usage: tuple[int, int, int],
    player_id: bytes,
    disc_region: str,
    flags: dict[str, bool],
    split_dubious_flags: tuple[bool, ...],
    time_metadata: tuple[tuple[float, ...], float, int, int, int],
    source_rkg_data: bytes,
    derive_finish_from_laps: bool = True,
    template_payload: bytes | None = None,
    core_version: bytes | None = None,
    opaque_fields: dict[str, bytes] | None = None,
) -> bytes:
    if version not in SUPPORTED_VERSIONS:
        raise ValueError("Footer version must be 1, 2, 3, 5, 6, or 7.")
    if not 0 <= category <= 0xFF:
        raise ValueError("Category must fit in one byte.")
    if not 0 <= shortcut_definition <= 0xFF:
        raise ValueError("Shortcut definition must fit in one byte.")
    if len(track_sha1) != 20:
        raise ValueError("Track SHA1 must be exactly 20 bytes.")
    if len(mushroom_usage) != 3 or any(not 0 <= lap <= 5 for lap in mushroom_usage):
        raise ValueError("Mushroom usage must contain three lap values from 0 to 5.")
    if len(player_id) != 8:
        raise ValueError("Player ID must be exactly 8 bytes (16 hexadecimal characters).")
    if len(split_dubious_flags) != 10:
        raise ValueError("Exactly ten per-split dubious-intersection flags must be supplied.")
    if any(split_dubious_flags) and version < 2:
        raise ValueError("Per-split dubious-intersection flags require footer version 2 or newer.")
    if disc_region not in DISC_REGION_CODES.values():
        raise ValueError("Disc region must be J, E, or P.")
    for name, (_, _, minimum_version) in FLAG_SPECS.items():
        if flags.get(name, False) and version < minimum_version:
            raise ValueError(f"{name} is only available in footer version {minimum_version} or newer.")

    stored_length = 0xE0 if version >= 7 else 0xD0
    payload_length = stored_length - 8
    if template_payload is not None:
        if len(template_payload) != payload_length:
            raise ValueError("Template footer version and selected version use different payload sizes.")
        payload = bytearray(template_payload)
    else:
        payload = bytearray(payload_length)

    if core_version is not None:
        if len(core_version) != 4:
            raise ValueError("CTGP CORE version must be exactly four bytes (8 hex characters).")
        payload[field_slice(payload_length, 0x64, 4)] = core_version
    if opaque_fields:
        for name, value in opaque_fields.items():
            try:
                offset, size, minimum_version = OPAQUE_CKGD_FIELDS[name]
            except KeyError as error:
                raise ValueError(f"Unknown editable CKGD block: {name}.") from error
            if version < minimum_version:
                raise ValueError(f"{name} is only present in footer version {minimum_version} or newer.")
            if len(value) != size:
                raise ValueError(f"{name} must be exactly {size} bytes.")
            target = field_slice(payload_length, offset, size)
            if offset == 0x0F:
                # Only bits 5-7 are padding; documented flags occupy bits 0-4.
                current = payload[target][0]
                payload[target] = bytes(((current & 0x1F) | (value[0] & 0xE0),))
            else:
                payload[target] = value

    payload[field_slice(payload_length, 0x08)] = bytes((version,))
    payload[field_slice(payload_length, 0x09)] = bytes((category,))
    payload[field_slice(payload_length, 0x0B)] = bytes((shortcut_definition,))
    for offset, lap in zip((0x0C, 0x0D, 0x0E), mushroom_usage):
        payload[field_slice(payload_length, offset)] = bytes((lap,))
    payload[field_slice(payload_length, 0x6C, 8)] = player_id
    payload[field_slice(payload_length, 0x74, 20)] = track_sha1

    # The wiki's bit suffixes are bit positions within each byte (LSB = bit 0).
    flags_byte = 0
    for name, (offset, bit_index, _) in FLAG_SPECS.items():
        if offset == 0x0A and flags.get(name, False):
            flags_byte |= 1 << bit_index
    payload[field_slice(payload_length, 0x0A)] = bytes((flags_byte,))

    flag_byte_0f_slice = field_slice(payload_length, 0x0F)
    flag_byte_0f = payload[flag_byte_0f_slice][0]
    for name, (offset, bit_index, minimum_version) in FLAG_SPECS.items():
        if offset != 0x0F or version < minimum_version:
            continue
        mask = 1 << bit_index
        if flags.get(name, False):
            flag_byte_0f |= mask
        else:
            flag_byte_0f &= ~mask
    payload[flag_byte_0f_slice] = bytes((flag_byte_0f,))

    # The documented bitstream begins at bit 6 of offset 0x62 and continues
    # into the following byte; leave the surrounding 14 padding bits intact.
    if version >= 2:
        split_flags_slice = field_slice(payload_length, 0x62, 2)
        split_flags_bytes = bytearray(payload[split_flags_slice])
        for split_index, enabled in enumerate(split_dubious_flags):
            if split_index < 2:
                # The slice's first byte is offset 0x63; the start offset
                # 0x62 is therefore the second byte in stored payload order.
                byte_index = 1
                bit_index = 6 + split_index
            else:
                byte_index = 0
                bit_index = split_index - 2
            mask = 1 << bit_index
            if enabled:
                split_flags_bytes[byte_index] |= mask
            else:
                split_flags_bytes[byte_index] &= ~mask
        payload[split_flags_slice] = bytes(split_flags_bytes)

    lap_differences, finish_difference, pause_ticks, start_timestamp, end_timestamp = time_metadata
    if len(lap_differences) != 10:
        raise ValueError("Exactly ten lap true-time differences must be supplied.")
    stored_lap_differences = tuple(
        struct.unpack(">f", struct.pack(">f", difference))[0]
        for difference in lap_differences
    )
    # Finish exact time must equal the sum of exact lap times when lap precision
    # is present. For finish-only precision, preserve the randomized delta.
    if derive_finish_from_laps and any(
        difference != 0.0
        for difference in stored_lap_differences[:min(source_rkg_data[0x10], 5)]
    ):
        finish_difference = exact_lap_total_ms(
            source_rkg_data, stored_lap_differences
        ) - packed_time_ms(source_rkg_data[0x04:0x07])
        finish_difference = struct.unpack(
            ">f", struct.pack(">f", finish_difference)
        )[0]
    for lap_index, difference in enumerate(stored_lap_differences):
        payload[field_slice(payload_length, 0x28 + lap_index * 4, 4)] = struct.pack(">f", difference)
    payload[field_slice(payload_length, 0x10, 8)] = pause_ticks.to_bytes(8, "big")
    payload[field_slice(payload_length, 0x18, 8)] = start_timestamp.to_bytes(8, "big")
    payload[field_slice(payload_length, 0x20, 8)] = end_timestamp.to_bytes(8, "big")
    payload[field_slice(payload_length, 0x60)] = disc_region.encode("ascii")
    payload[field_slice(payload_length, 0x68, 4)] = struct.pack(">f", finish_difference)

    # The footer is stored backwards from its marker: payload, length, then CKGD.
    return bytes(payload) + struct.pack(">I", stored_length) + CKGD_MAGIC


def inject_rkg(rkg_data: bytes, footer: bytes) -> bytes:
    base_length = rkg_base_length(rkg_data)
    if len(rkg_data) != base_length:
        raise ValueError(
            "Choose a normal RKG without an existing footer. Select a CRKG separately as the template."
        )
    verify_crc(rkg_data, base_length - 4, "RKG base")
    content = rkg_data + footer
    return content + struct.pack(">I", zlib.crc32(content) & 0xFFFFFFFF)


def detect_track_name(rkg_data: bytes) -> str:
    track_id = rkg_data[0x07] >> 2
    return NINTENDO_TRACKS.get(track_id, f"Unknown Nintendo track ID 0x{track_id:02X}")


class RkgInjectorApp:
    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        self.root.title("RKG → CRKG Footer Injector")
        self.root.minsize(760, 850)
        self.rkg_path = tk.StringVar()
        self.batch_folder_value = tk.StringVar()
        self.template_path = tk.StringVar()
        self.template_payload_cache: bytes | None = None
        self.template_version_cache: int | None = None
        self.output_path = tk.StringVar()
        self.sha1_value = tk.StringVar()
        self.auto_sha1_value: str | None = None
        self.player_id_value = tk.StringVar()
        self.auto_player_id_value: str | None = None
        self.disc_region_value = tk.StringVar(value="NTSC-U (RMCE01)")
        self.flag_values = {name: tk.BooleanVar(value=False) for name in FLAG_SPECS}
        self.split_dubious_values = [tk.BooleanVar(value=False) for _ in range(10)]
        self.random_rtc_value = tk.BooleanVar(value=True)
        self.start_ticks_value = tk.StringVar(value="0")
        self.end_ticks_value = tk.StringVar(value="0")
        self.pause_ticks_value = tk.StringVar(value="0")
        self.manual_laps_value = tk.BooleanVar(value=False)
        self.manual_lap_differences = [tk.StringVar(value="0.0") for _ in range(10)]
        self.manual_finish_value = tk.BooleanVar(value=False)
        self.finish_difference_value = tk.StringVar(value="0.0")
        self.manual_mushroom_value = tk.BooleanVar(value=False)
        self.mushroom_lap_values = [tk.StringVar(value="0") for _ in range(3)]
        self.core_version_value = tk.StringVar(value="")
        self.opaque_field_values = {
            name: tk.StringVar(value="") for name in OPAQUE_CKGD_FIELDS
        }
        self.leaderboard_button: ttk.Button | None = None
        self.batch_button: ttk.Button | None = None
        self.batch_index = 0
        self.batch_total = 0
        self.batch_failures: list[tuple[str, str]] = []
        self.batch_files: list[Path] = []
        self.batch_successes = 0
        self.batch_original_rkg_path = ""
        self.batch_fetch_template_value = tk.BooleanVar(value=True)
        self.batch_original_template_payload: bytes | None = None
        self.batch_original_template_version: int | None = None
        self.batch_original_template_path = ""
        self.batch_original_version = ""
        self.batch_original_template_status = ""
        self.batch_original_disc_region = ""
        self.lookback_days_value = tk.StringVar(value="7")
        self.template_status = tk.StringVar(value="No CRKG template selected.")
        self.progress_status = tk.StringVar(value="Ready.")
        self.progress_value = tk.DoubleVar(value=0.0)
        self.progress_bar: ttk.Progressbar | None = None
        self.category_value = tk.StringVar(value=next(iter(CATEGORY_OPTIONS)))
        self.version_value = tk.StringVar(value="1")
        self.shortcut_value = tk.StringVar(value="0")
        self.track_status = tk.StringVar(value="Select an RKG file to inspect its track.")
        self._build_ui()
        self._install_scroll_bindings()

    def _build_ui(self) -> None:
        container = ttk.Frame(self.root)
        container.grid(row=0, column=0, sticky="nsew")
        self.root.columnconfigure(0, weight=1)
        self.root.rowconfigure(0, weight=1)
        container.columnconfigure(0, weight=1)
        container.rowconfigure(0, weight=1)

        canvas = tk.Canvas(container, highlightthickness=0)
        self._canvas = canvas
        scrollbar = ttk.Scrollbar(container, orient="vertical", command=canvas.yview)
        canvas.configure(yscrollcommand=scrollbar.set)
        canvas.grid(row=0, column=0, sticky="nsew")
        scrollbar.grid(row=0, column=1, sticky="ns")
        frame = ttk.Frame(canvas, padding=18)
        canvas_window = canvas.create_window((0, 0), window=frame, anchor="nw")
        frame.columnconfigure(1, weight=1)

        def update_scroll_region(event) -> None:
            del event
            canvas.configure(scrollregion=canvas.bbox("all"))

        def resize_content(event) -> None:
            canvas.itemconfigure(canvas_window, width=event.width)

        frame.bind("<Configure>", update_scroll_region)
        canvas.bind("<Configure>", resize_content)

        ttk.Label(frame, text="CRKG Footer Injector", font=("Segoe UI", 18, "bold")).grid(
            row=0, column=0, columnspan=3, sticky="w", pady=(0, 4)
        )
        ttk.Label(
            frame,
            text="Add a CKGD footer to a normal RKG. Use a local CRKG or random same-category Chadsoft ghost as a template, then edit documented fields and reserved bytes below.",
            wraplength=620,
        ).grid(row=1, column=0, columnspan=3, sticky="w", pady=(0, 16))

        self._file_row(frame, 2, "Input RKG", self.rkg_path, self._choose_rkg)
        self.batch_button = ttk.Button(
            frame, text="Automate RKG folder…", command=self._choose_batch_folder
        )
        self.batch_button.grid(row=2, column=3, sticky="ew", padx=(6, 4), pady=5)
        ttk.Checkbutton(
            frame,
            text="Chadsoft per file",
            variable=self.batch_fetch_template_value,
        ).grid(row=2, column=4, columnspan=2, sticky="w", padx=(4, 2), pady=5)
        ttk.Checkbutton(
            frame,
            text="Fetch a random Chadsoft ghost for each RKG in folder mode",
            variable=self.batch_fetch_template_value,
        ).grid(row=2, column=6, columnspan=4, sticky="w", padx=(8, 2), pady=5)
        self._file_row(frame, 3, "CRKG template (optional)", self.template_path, self._choose_template)
        self.leaderboard_button = ttk.Button(
            frame,
            text="Random Chadsoft ghost",
            command=self._choose_leaderboard_template,
        )
        self.leaderboard_button.grid(row=3, column=3, sticky="ew", padx=(6, 4), pady=5)
        ttk.Label(frame, text="days back").grid(row=3, column=4, sticky="e", pady=5)
        ttk.Entry(frame, textvariable=self.lookback_days_value, width=4).grid(
            row=3, column=5, sticky="w", padx=(4, 0), pady=5
        )
        self._file_row(frame, 4, "Save folder", self.output_path, self._choose_output)
        ttk.Label(frame, textvariable=self.template_status, foreground="#555555").grid(
            row=4, column=3, columnspan=3, sticky="w", padx=(6, 0), pady=5
        )

        ttk.Label(frame, textvariable=self.track_status, foreground="#555555").grid(
            row=5, column=1, columnspan=2, sticky="w", pady=(2, 12)
        )
        self.progress_bar = ttk.Progressbar(
            frame,
            variable=self.progress_value,
            maximum=100.0,
            mode="determinate",
        )
        self.progress_bar.grid(row=5, column=3, columnspan=3, sticky="ew", padx=(6, 4), pady=(2, 2))
        ttk.Label(frame, textvariable=self.progress_status, foreground="#555555").grid(
            row=6, column=3, columnspan=3, sticky="w", padx=(6, 4), pady=(0, 8)
        )

        ttk.Label(frame, text="Footer version").grid(row=6, column=0, sticky="w", pady=5)
        ttk.Combobox(
            frame, textvariable=self.version_value, values=[str(v) for v in SUPPORTED_VERSIONS],
            state="readonly", width=12,
        ).grid(row=6, column=1, sticky="w", pady=5)

        ttk.Label(frame, text="Category").grid(row=7, column=0, sticky="w", pady=5)
        ttk.Combobox(
            frame, textvariable=self.category_value, values=list(CATEGORY_OPTIONS),
            state="readonly", width=38,
        ).grid(row=7, column=1, columnspan=2, sticky="w", pady=5)

        ttk.Label(frame, text="Shortcut definition (byte)").grid(row=8, column=0, sticky="w", pady=5)
        ttk.Entry(frame, textvariable=self.shortcut_value, width=14).grid(row=8, column=1, sticky="w", pady=5)
        ttk.Label(frame, text="0 = normal; nonzero = shortcut where applicable").grid(
            row=8, column=2, sticky="w", padx=(8, 0), pady=5
        )

        ttk.Label(frame, text="Track SHA1 (40 hex characters)").grid(row=9, column=0, sticky="w", pady=5)
        ttk.Entry(frame, textvariable=self.sha1_value, width=46).grid(
            row=9, column=1, columnspan=2, sticky="ew", pady=5
        )
        ttk.Label(
            frame,
            text="Nintendo SHA1 is looked up on Chadsoft; disc region is inferred from the RKG country code (Extended Regions v1.2).",
            wraplength=570,
        ).grid(row=10, column=1, columnspan=2, sticky="w", pady=(0, 12))

        ttk.Label(frame, text="CTGP player ID (16 hex characters)").grid(
            row=11, column=0, sticky="w", pady=5
        )
        ttk.Entry(frame, textvariable=self.player_id_value, width=24).grid(
            row=11, column=1, sticky="w", pady=5
        )
        ttk.Label(
            frame,
            text="Auto-generated from the selected RKG's Mii; edit to use a specific ID.",
            wraplength=400,
        ).grid(row=12, column=1, columnspan=2, sticky="w", pady=(0, 12))

        ttk.Label(frame, text="Disc region").grid(row=13, column=0, sticky="w", pady=5)
        ttk.Combobox(
            frame,
            textvariable=self.disc_region_value,
            values=list(DISC_REGION_CODES),
            state="readonly",
            width=22,
        ).grid(row=13, column=1, sticky="w", pady=5)

        flags_frame = ttk.LabelFrame(frame, text="CTGP flags", padding=8)
        flags_frame.grid(row=14, column=0, columnspan=3, sticky="ew", pady=(8, 4))
        for index, name in enumerate(FLAG_SPECS):
            ttk.Checkbutton(
                flags_frame,
                text=f"{name} (v{FLAG_SPECS[name][2]}+)",
                variable=self.flag_values[name],
            ).grid(row=index // 2, column=index % 2, sticky="w", padx=(2, 18), pady=2)

        split_flags_frame = ttk.LabelFrame(
            frame,
            text="Per-split dubious intersection flags (10 splits; footer v2+)",
            padding=8,
        )
        split_flags_frame.grid(row=15, column=0, columnspan=6, sticky="ew", pady=(8, 4))
        for index, variable in enumerate(self.split_dubious_values):
            ttk.Checkbutton(
                split_flags_frame,
                text=f"Split {index + 1}",
                variable=variable,
            ).grid(row=index // 5, column=index % 5, sticky="w", padx=(4, 18), pady=2)

        timing_frame = ttk.LabelFrame(frame, text="RTC run timing", padding=8)
        timing_frame.grid(row=16, column=0, columnspan=6, sticky="ew", pady=(8, 4))
        ttk.Checkbutton(
            timing_frame,
            text="Randomize start/end timestamps on the RKG date",
            variable=self.random_rtc_value,
        ).grid(row=0, column=0, columnspan=4, sticky="w", pady=2)
        ttk.Label(timing_frame, text="Start RTC ticks").grid(row=1, column=0, sticky="w", pady=3)
        ttk.Entry(timing_frame, textvariable=self.start_ticks_value, width=28).grid(
            row=1, column=1, sticky="w", padx=(6, 18), pady=3
        )
        ttk.Label(timing_frame, text="End RTC ticks").grid(row=1, column=2, sticky="w", pady=3)
        ttk.Entry(timing_frame, textvariable=self.end_ticks_value, width=28).grid(
            row=1, column=3, sticky="w", padx=(6, 18), pady=3
        )
        ttk.Label(timing_frame, text="Pause duration (RTC ticks)").grid(
            row=2, column=0, sticky="w", pady=3
        )
        ttk.Entry(timing_frame, textvariable=self.pause_ticks_value, width=28).grid(
            row=2, column=1, sticky="w", padx=(6, 18), pady=3
        )
        ttk.Label(
            timing_frame,
            text="Uncheck randomization to enter the full big-endian RTC tick values manually.",
        ).grid(row=3, column=0, columnspan=4, sticky="w", pady=(4, 2))

        precision_frame = ttk.LabelFrame(
            frame,
            text="Exact timing corrections (milliseconds)",
            padding=8,
        )
        precision_frame.grid(row=17, column=0, columnspan=6, sticky="ew", pady=(8, 4))
        ttk.Checkbutton(
            precision_frame,
            text="Use my ten lap-difference values instead of template-based generation",
            variable=self.manual_laps_value,
        ).grid(row=0, column=0, columnspan=10, sticky="w", pady=2)
        for index, variable in enumerate(self.manual_lap_differences):
            ttk.Label(precision_frame, text=f"Lap {index + 1}").grid(
                row=1 + index // 5 * 2, column=index % 5 * 2, sticky="w", padx=(4, 2), pady=2
            )
            ttk.Entry(precision_frame, textvariable=variable, width=10).grid(
                row=1 + index // 5 * 2, column=index % 5 * 2 + 1, sticky="w", padx=(0, 10), pady=2
            )
        ttk.Checkbutton(
            precision_frame,
            text="Set finish difference manually (otherwise it is derived from lap times when present)",
            variable=self.manual_finish_value,
        ).grid(row=5, column=0, columnspan=8, sticky="w", pady=(7, 2))
        ttk.Label(precision_frame, text="Finish delta").grid(row=6, column=0, sticky="w", padx=(4, 2), pady=2)
        ttk.Entry(precision_frame, textvariable=self.finish_difference_value, width=12).grid(
            row=6, column=1, sticky="w", pady=2
        )

        advanced_frame = ttk.LabelFrame(frame, text="Additional CKGD header fields", padding=8)
        advanced_frame.grid(row=18, column=0, columnspan=6, sticky="ew", pady=(8, 4))
        ttk.Checkbutton(
            advanced_frame,
            text="Set mushroom-use laps manually (otherwise infer them from the source RKG inputs)",
            variable=self.manual_mushroom_value,
        ).grid(row=0, column=0, columnspan=6, sticky="w", pady=2)
        for index, variable in enumerate(self.mushroom_lap_values):
            ttk.Label(advanced_frame, text=f"Mushroom {index + 1} lap (0 = unused)").grid(
                row=1, column=index * 2, sticky="w", padx=(4, 2), pady=2
            )
            ttk.Entry(advanced_frame, textvariable=variable, width=6).grid(
                row=1, column=index * 2 + 1, sticky="w", padx=(0, 12), pady=2
            )
        ttk.Label(advanced_frame, text="CTGP CORE version (4 bytes, 8 hex characters)").grid(
            row=2, column=0, columnspan=2, sticky="w", padx=(4, 2), pady=3
        )
        ttk.Entry(advanced_frame, textvariable=self.core_version_value, width=12).grid(
            row=2, column=2, sticky="w", padx=(4, 0), pady=3
        )
        ttk.Label(
            advanced_frame,
            text="Leave empty to retain the template value (or zeros without a template).",
        ).grid(row=2, column=3, columnspan=3, sticky="w", padx=(8, 0), pady=3)
        ttk.Label(
            advanced_frame,
            text="Optional raw hex overrides for padding/reserved/security fields; blank keeps template bytes or zero defaults.",
            wraplength=850,
        ).grid(row=3, column=0, columnspan=6, sticky="w", padx=4, pady=(8, 3))
        for index, (name, variable) in enumerate(self.opaque_field_values.items()):
            _, size, minimum_version = OPAQUE_CKGD_FIELDS[name]
            row = 4 + index
            ttk.Label(advanced_frame, text=f"{name} (v{minimum_version}+)").grid(
                row=row, column=0, columnspan=2, sticky="w", padx=(4, 4), pady=2
            )
            ttk.Entry(advanced_frame, textvariable=variable, width=min(2 * size + 2, 80)).grid(
                row=row, column=2, columnspan=4, sticky="ew", padx=(2, 4), pady=2
            )

        ttk.Separator(frame).grid(row=19, column=0, columnspan=6, sticky="ew", pady=10)
        ttk.Button(frame, text="Create CRKG", command=self._create).grid(
            row=20, column=1, sticky="e", ipadx=20, ipady=7
        )

    def _install_scroll_bindings(self) -> None:
        """Install wheel handlers ahead of ttk class bindings on all descendants."""

        def scroll(event):
            if getattr(event, "num", None) == 4:
                units = -3
            elif getattr(event, "num", None) == 5:
                units = 3
            else:
                delta = getattr(event, "delta", 0)
                if not delta:
                    return None
                notches = max(1, abs(delta) // 120)
                units = -int(math.copysign(notches * 3, delta))
            self._canvas.yview_scroll(units, "units")
            return "break"

        def add_tag(widget) -> None:
            widget.bind("<MouseWheel>", scroll, add="+")
            widget.bind("<Button-4>", scroll, add="+")
            widget.bind("<Button-5>", scroll, add="+")
            for child in widget.winfo_children():
                add_tag(child)

        add_tag(self.root)

    def _set_progress(self, message: str, fraction: float | None = None) -> None:
        """Set progress from the Tk thread; fraction is normalized to 0..1."""
        self.progress_status.set(message)
        if fraction is not None:
            self.progress_value.set(max(0.0, min(100.0, fraction * 100.0)))
        self.root.update_idletasks()

    def _queue_progress(self, message: str, fraction: float | None = None) -> None:
        """Schedule a progress update safely from a worker thread."""
        self.root.after(0, lambda: self._set_progress(message, fraction))

    @staticmethod
    def _file_row(
        parent: ttk.Frame,
        row: int,
        label: str,
        variable: tk.StringVar,
        command,
    ) -> None:
        ttk.Label(parent, text=label).grid(row=row, column=0, sticky="w", pady=5)
        ttk.Entry(parent, textvariable=variable).grid(row=row, column=1, sticky="ew", padx=8, pady=5)
        ttk.Button(parent, text="Browse…", command=command).grid(row=row, column=2, sticky="ew", pady=5)

    def _auto_select_region(self, rkg_data: bytes) -> None:
        region_code = rkg_disc_region(rkg_data)
        for label, code in DISC_REGION_CODES.items():
            if code == region_code:
                self.disc_region_value.set(label)
                self.template_status.set(
                    f"Disc region auto-selected from ghost country code "
                    f"0x{rkg_data[0x34]:02X}: {label}"
                )
                return

    def _choose_rkg(self) -> None:
        path = filedialog.askopenfilename(
            title="Select normal RKG", filetypes=(("RKG files", "*.rkg"), ("All files", "*.*"))
        )
        if not path:
            return
        current_player_id = self.player_id_value.get().strip().replace(" ", "").upper()
        if self.auto_player_id_value is not None and current_player_id == self.auto_player_id_value:
            self.player_id_value.set("")
        self.auto_player_id_value = None
        current_sha1 = self.sha1_value.get().strip().replace(" ", "").upper()
        if self.auto_sha1_value is not None and current_sha1 == self.auto_sha1_value:
            self.sha1_value.set("")
            current_sha1 = ""
        self.auto_sha1_value = None
        self.rkg_path.set(path)
        try:
            data = Path(path).read_bytes()
            rkg_base_length(data)
            self._auto_select_region(data)
            template_payload = None
            if self.template_payload_cache is not None:
                template_payload = self.template_payload_cache
            elif self.template_path.get():
                template_payload, _ = ckgd_payload_from_template(
                    Path(self.template_path.get()).read_bytes()
                )
            mushroom_laps = mushroom_usage_from_rkg(data, template_payload)
            default_player_id = stable_player_id(data).hex().upper()
            if not self.player_id_value.get().strip():
                self.player_id_value.set(default_player_id)
                self.auto_player_id_value = default_player_id
            sha_note = ""
            if not self.sha1_value.get().strip():
                slot_id = data[0x07] >> 2
                if slot_id in NINTENDO_TRACKS:
                    category_id = CATEGORY_OPTIONS[self.category_value.get()]
                    sha_note = "  |  looking up Chadsoft track SHA1…"
                    self._resolve_nintendo_sha1_async(path, data, category_id)
            self.track_status.set(
                f"Detected: {detect_track_name(data)}  |  RKG date: "
                f"{rkg_recording_date(data).isoformat()}  |  Mushroom laps: "
                f"{'-'.join(map(str, mushroom_laps))} (0 = unused){sha_note}"
            )
        except (OSError, ValueError) as error:
            self.track_status.set("Could not inspect the selected RKG.")
            messagebox.showerror("Invalid RKG", str(error), parent=self.root)

    def _resolve_nintendo_sha1_async(
        self,
        source_path: str,
        rkg_data: bytes,
        category: int,
    ) -> None:
        slot_id = rkg_data[0x07] >> 2
        self._set_progress(
            f"Looking up {NINTENDO_TRACKS[slot_id]} SHA1 on Chadsoft…",
            0.0,
        )
        self.template_status.set(
            f"Looking up {NINTENDO_TRACKS[slot_id]} SHA1 on Chadsoft (retrying transient failures)…"
        )

        def lookup() -> None:
            try:
                result = resolve_chadsoft_track_sha1(
                    rkg_data,
                    category,
                    progress_callback=self._queue_progress,
                )
                error_text = None
            except Exception as error:
                result = None
                error_text = str(error)
            self.root.after(
                0,
                lambda: self._nintendo_sha1_lookup_complete(
                    source_path, result, error_text
                ),
            )

        threading.Thread(target=lookup, daemon=True).start()

    def _nintendo_sha1_lookup_complete(
        self,
        source_path: str,
        track_sha1: bytes | None,
        error_text: str | None,
    ) -> None:
        if self.rkg_path.get() != source_path or self.sha1_value.get().strip():
            return
        if track_sha1 is None:
            self.template_status.set(f"Chadsoft SHA1 lookup failed: {error_text}")
            self._set_progress("Nintendo SHA1 lookup failed.")
            return
        detected_sha1 = track_sha1.hex().upper()
        self.sha1_value.set(detected_sha1)
        self.auto_sha1_value = detected_sha1
        self.template_status.set(f"Nintendo track SHA1 found on Chadsoft: {detected_sha1}")
        self._set_progress("Nintendo SHA1 lookup complete.", 1.0)

    def _choose_template(self) -> None:
        path = filedialog.askopenfilename(
            title="Select CRKG template",
            filetypes=(("RKG / CRKG files", "*.rkg"), ("All files", "*.*")),
        )
        if not path:
            return
        try:
            data = Path(path).read_bytes()
            payload, version = ckgd_payload_from_template(data)
        except (OSError, ValueError) as error:
            messagebox.showerror("Invalid CRKG template", str(error), parent=self.root)
            return
        self.template_path.set(path)
        self.template_payload_cache = payload
        self.template_version_cache = version
        self._auto_select_region(data[:rkg_base_length(data)])
        self.template_status.set(f"Template loaded: {Path(path).name}")
        self._apply_template_to_ui(payload, version)

    def _apply_template_to_ui(self, payload: bytes, version: int) -> None:
        self.version_value.set(str(version))
        payload_length = len(payload)
        hash_slice = field_slice(payload_length, 0x74, 20)
        self.sha1_value.set(payload[hash_slice].hex().upper())
        self.auto_sha1_value = None
        category_id = payload[field_slice(payload_length, 0x09)][0]
        shortcut = payload[field_slice(payload_length, 0x0B)][0]
        for label, value in CATEGORY_OPTIONS.items():
            if value == category_id:
                self.category_value.set(label)
                break
        self.shortcut_value.set(str(shortcut))
        region_letter = payload[field_slice(payload_length, 0x60)][0:1].decode("ascii", errors="ignore")
        for label, code in DISC_REGION_CODES.items():
            if code == region_letter:
                self.disc_region_value.set(label)
                break
        if self.rkg_path.get():
            try:
                self._auto_select_region(Path(self.rkg_path.get()).read_bytes())
            except OSError:
                pass
        flags_byte = payload[field_slice(payload_length, 0x0A)][0]
        flags_byte_0f = payload[field_slice(payload_length, 0x0F)][0]
        for name, (offset, bit_index, minimum_version) in FLAG_SPECS.items():
            if offset == 0x0A:
                is_set = bool(flags_byte & (1 << bit_index))
            else:
                is_set = version >= minimum_version and bool(flags_byte_0f & (1 << bit_index))
            self.flag_values[name].set(is_set)

        split_bits = payload[field_slice(payload_length, 0x62, 2)]
        for split_index, variable in enumerate(self.split_dubious_values):
            if version < 2:
                is_set = False
            elif split_index < 2:
                is_set = bool(split_bits[1] & (1 << (6 + split_index)))
            else:
                is_set = bool(split_bits[0] & (1 << (split_index - 2)))
            variable.set(is_set)

        self.pause_ticks_value.set(
            str(int.from_bytes(payload[field_slice(payload_length, 0x10, 8)], "big"))
        )
        self.start_ticks_value.set(
            str(int.from_bytes(payload[field_slice(payload_length, 0x18, 8)], "big"))
        )
        self.end_ticks_value.set(
            str(int.from_bytes(payload[field_slice(payload_length, 0x20, 8)], "big"))
        )
        template_laps = [
            struct.unpack(">f", payload[field_slice(payload_length, 0x28 + i * 4, 4)])[0]
            for i in range(10)
        ]
        for variable, value in zip(self.manual_lap_differences, template_laps):
            variable.set(format(value, ".9g"))
        finish_delta = struct.unpack(
            ">f", payload[field_slice(payload_length, 0x68, 4)]
        )[0]
        self.finish_difference_value.set(format(finish_delta, ".9g"))
        for index, offset in enumerate((0x0C, 0x0D, 0x0E)):
            self.mushroom_lap_values[index].set(
                str(payload[field_slice(payload_length, offset)][0])
            )
        self.core_version_value.set(
            payload[field_slice(payload_length, 0x64, 4)].hex().upper()
        )
        for name, variable in self.opaque_field_values.items():
            offset, size, minimum_version = OPAQUE_CKGD_FIELDS[name]
            if version >= minimum_version:
                variable.set(payload[field_slice(payload_length, offset, size)].hex().upper())
            else:
                variable.set("")
        if self.rkg_path.get():
            try:
                rkg_data = Path(self.rkg_path.get()).read_bytes()
                mushroom_laps = mushroom_usage_from_rkg(rkg_data, payload)
                self.track_status.set(
                    f"Detected: {detect_track_name(rkg_data)}  |  RKG date: "
                    f"{rkg_recording_date(rkg_data).isoformat()}  |  Mushroom laps: "
                    f"{'-'.join(map(str, mushroom_laps))} (0 = unused)"
                )
            except (OSError, ValueError) as error:
                messagebox.showerror("Could not inspect RKG inputs", str(error), parent=self.root)

    def _choose_leaderboard_template(self) -> None:
        try:
            if not self.rkg_path.get():
                raise ValueError("Select the source RKG first so its track slot and recording date are known.")
            source_path = Path(self.rkg_path.get())
            rkg_data = source_path.read_bytes()
            sha1_text = self.sha1_value.get().strip().replace(" ", "")
            category = CATEGORY_OPTIONS[self.category_value.get()]
            track_sha1: bytes | None
            if sha1_text:
                try:
                    track_sha1 = bytes.fromhex(sha1_text)
                except ValueError as error:
                    raise ValueError("Track SHA1 must contain only hexadecimal characters.") from error
                if len(track_sha1) != 20:
                    raise ValueError("Track SHA1 must be exactly 40 hexadecimal characters.")
            else:
                slot_id = rkg_data[0x07] >> 2
                if slot_id not in NINTENDO_TRACKS:
                    raise ValueError("Enter the track SHA1 before searching Chadsoft for a custom track.")
                track_sha1 = None
            try:
                days_back = int(self.lookback_days_value.get())
            except ValueError as error:
                raise ValueError("Date lookback must be a whole number of days.") from error

            self.template_status.set(
                "Looking up Nintendo SHA1 on Chadsoft and searching leaderboard…"
                if track_sha1 is None
                else "Searching Chadsoft leaderboard…"
            )
            self._set_progress("Preparing Chadsoft lookup…", 0.0)
            if self.leaderboard_button is not None:
                self.leaderboard_button.state(["disabled"])

            def fetch_template() -> None:
                try:
                    result = download_random_leaderboard_crkg(
                        rkg_data,
                        track_sha1,
                        category,
                        days_back,
                        progress_callback=self._queue_progress,
                    )
                    error_text = None
                except Exception as error:
                    result = None
                    error_text = str(error)
                self.root.after(
                    0,
                    lambda: self._leaderboard_template_complete(result, error_text),
                )

            threading.Thread(target=fetch_template, daemon=True).start()
        except (OSError, ValueError) as error:
            self.template_status.set("Chadsoft template search failed.")
            messagebox.showerror("Chadsoft template unavailable", str(error), parent=self.root)

    def _leaderboard_template_complete(
        self,
        result: tuple[bytes, str] | None,
        error_text: str | None,
    ) -> None:
        if self.leaderboard_button is not None:
            self.leaderboard_button.state(["!disabled"])
        if result is None:
            self.template_status.set("Chadsoft template search failed.")
            self._set_progress("Chadsoft lookup failed.")
            messagebox.showerror(
                "Chadsoft template unavailable",
                error_text or "No downloadable ghost was found.",
                parent=self.root,
            )
            return
        ghost_data, ghost_url = result
        try:
            payload, version = ckgd_payload_from_template(ghost_data)
        except ValueError as error:
            self.template_status.set("Downloaded Chadsoft ghost was invalid.")
            messagebox.showerror("Invalid Chadsoft ghost", str(error), parent=self.root)
            return
        self.template_payload_cache = payload
        self.template_version_cache = version
        self.template_path.set(ghost_url)
        self._auto_select_region(ghost_data[:rkg_base_length(ghost_data)])
        self.template_status.set(
            f"Chadsoft ghost loaded ({rkg_recording_date(ghost_data).isoformat()}): "
            f"{urlparse(ghost_url).path.rsplit('/', 1)[-1]}"
        )
        self._apply_template_to_ui(payload, version)
        self._set_progress("Chadsoft template loaded.", 1.0)

    def _choose_output(self) -> None:
        path = filedialog.askdirectory(title="Choose folder for the generated CRKG")
        if path:
            self.output_path.set(path)

    def _choose_batch_folder(self) -> None:
        source_folder = filedialog.askdirectory(title="Choose folder containing normal RKG ghosts")
        if not source_folder:
            return
        if not self.output_path.get() or not Path(self.output_path.get()).is_dir():
            messagebox.showerror(
                "Save folder required",
                "Choose the output/save folder before starting folder automation.",
                parent=self.root,
            )
            return

        valid_files: list[Path] = []
        skipped = 0
        for path in sorted(Path(source_folder).glob("*.rkg")):
            try:
                data = path.read_bytes()
                base_length = rkg_base_length(data)
                if len(data) != base_length:
                    skipped += 1  # Ignore CRKG files that already have a footer.
                    continue
                verify_crc(data, base_length - 4, "RKG base")
                valid_files.append(path)
            except (OSError, ValueError):
                skipped += 1

        if not valid_files:
            messagebox.showinfo(
                "No normal RKG files found",
                f"No valid normal RKG ghosts were found in the selected folder. {skipped} file(s) skipped.",
                parent=self.root,
            )
            return
        if (
            not self.batch_fetch_template_value.get()
            and not self.template_path.get()
            and self.template_payload_cache is None
        ):
            if not messagebox.askyesno(
                "No CRKG template",
                "No local or Chadsoft CRKG template is selected. Continue using zero/default footer data for all ghosts?",
                parent=self.root,
            ):
                return

        self.batch_files = valid_files
        self.batch_index = 0
        self.batch_total = len(valid_files)
        self.batch_successes = 0
        self.batch_failures = []
        self.batch_original_rkg_path = self.rkg_path.get()
        self.batch_original_template_payload = self.template_payload_cache
        self.batch_original_template_version = self.template_version_cache
        self.batch_original_template_path = self.template_path.get()
        self.batch_original_version = self.version_value.get()
        self.batch_original_template_status = self.template_status.get()
        self.batch_original_disc_region = self.disc_region_value.get()
        if self.batch_button is not None:
            self.batch_button.state(["disabled"])
        self._set_progress(
            f"Starting folder automation: {self.batch_total} RKG file(s), {skipped} skipped…",
            0.0,
        )
        self.root.after(10, self._process_next_batch_file)

    def _process_next_batch_file(self) -> None:
        if self.batch_index >= self.batch_total:
            self.rkg_path.set(self.batch_original_rkg_path)
            self.template_payload_cache = self.batch_original_template_payload
            self.template_version_cache = self.batch_original_template_version
            self.template_path.set(self.batch_original_template_path)
            if self.batch_original_version:
                self.version_value.set(self.batch_original_version)
            if self.batch_original_template_status:
                self.template_status.set(self.batch_original_template_status)
            if self.batch_original_disc_region:
                self.disc_region_value.set(self.batch_original_disc_region)
            if self.batch_button is not None:
                self.batch_button.state(["!disabled"])
            self._set_progress(
                f"Folder automation complete: {self.batch_successes}/{self.batch_total} created; "
                f"{len(self.batch_failures)} failed.",
                1.0,
            )
            if self.batch_failures:
                details = "\n".join(
                    f"{name}: {reason}" for name, reason in self.batch_failures[:10]
                )
                if len(self.batch_failures) > 10:
                    details += f"\n…and {len(self.batch_failures) - 10} more."
                messagebox.showwarning(
                    "Folder automation finished",
                    f"Created {self.batch_successes} of {self.batch_total} CRKG files.\n\n{details}",
                    parent=self.root,
                )
            else:
                messagebox.showinfo(
                    "Folder automation finished",
                    f"Successfully created {self.batch_successes} CRKG files.",
                    parent=self.root,
                )
            self.batch_files = []
            self.batch_total = 0
            self.batch_index = 0
            return

        current_file = self.batch_files[self.batch_index]
        self.rkg_path.set(str(current_file))
        self.batch_index += 1
        try:
            batch_data = current_file.read_bytes()
            self._auto_select_region(batch_data)
            if self.auto_player_id_value is not None:
                player_id = stable_player_id(batch_data).hex().upper()
                self.player_id_value.set(player_id)
                self.auto_player_id_value = player_id
            if self.auto_sha1_value is not None:
                self.sha1_value.set("")
                self.auto_sha1_value = None
        except (OSError, ValueError):
            pass
        if self.batch_fetch_template_value.get():
            self._fetch_batch_chadsoft_template(current_file)
            return
        success = self._create(show_success=False)
        if success:
            self.batch_successes += 1
        else:
            self.batch_failures.append((current_file.name, self.last_create_error))
        self.root.after(10, self._process_next_batch_file)

    def _fetch_batch_chadsoft_template(self, source_path: Path) -> None:
        """Fetch one date/category-matched Chadsoft ghost for the current batch RKG."""
        try:
            rkg_data = source_path.read_bytes()
            sha1_text = self.sha1_value.get().strip().replace(" ", "")
            category = CATEGORY_OPTIONS[self.category_value.get()]
            track_sha1: bytes | None = None
            if sha1_text:
                try:
                    track_sha1 = bytes.fromhex(sha1_text)
                except ValueError as error:
                    raise ValueError("Track SHA1 must contain only hexadecimal characters.") from error
                if len(track_sha1) != 20:
                    raise ValueError("Track SHA1 must be exactly 40 hexadecimal characters.")
            elif (rkg_data[0x07] >> 2) not in NINTENDO_TRACKS:
                raise ValueError(
                    f"{source_path.name}: enter a track SHA1 for custom tracks before folder automation."
                )
            try:
                days_back = int(self.lookback_days_value.get())
            except ValueError as error:
                raise ValueError("Date lookback must be a whole number of days.") from error
        except (OSError, ValueError) as error:
            self.batch_failures.append((source_path.name, str(error)))
            self.root.after(10, self._process_next_batch_file)
            return

        current_index = self.batch_index
        base_progress = (current_index - 1) / self.batch_total
        progress_span = 1.0 / self.batch_total

        def report_download_progress(message: str, fraction: float | None) -> None:
            overall = None if fraction is None else base_progress + progress_span * fraction * 0.65
            self._queue_progress(
                f"File {current_index}/{self.batch_total} ({source_path.name}): {message}",
                overall,
            )

        report_download_progress("Looking up track SHA1 / downloading its Chadsoft ghost…", 0.0)
        if self.batch_button is not None:
            self.batch_button.state(["disabled"])

        def fetch() -> None:
            try:
                result = download_random_leaderboard_crkg(
                    rkg_data,
                    track_sha1,
                    category,
                    days_back,
                    progress_callback=report_download_progress,
                )
                error_text = None
            except Exception as error:
                result = None
                error_text = str(error)
            self.root.after(
                0,
                lambda: self._batch_chadsoft_template_complete(
                    source_path, result, error_text
                ),
            )

        threading.Thread(target=fetch, daemon=True).start()

    def _batch_chadsoft_template_complete(
        self,
        source_path: Path,
        result: tuple[bytes, str] | None,
        error_text: str | None,
    ) -> None:
        if self.batch_button is not None:
            self.batch_button.state(["disabled"])
        if result is None:
            self.batch_failures.append((source_path.name, error_text or "Chadsoft lookup failed"))
            self.root.after(10, self._process_next_batch_file)
            return

        ghost_data, ghost_url = result
        try:
            payload, version = ckgd_payload_from_template(ghost_data)
        except ValueError as error:
            self.batch_failures.append((source_path.name, f"Downloaded CRKG invalid: {error}"))
            self.root.after(10, self._process_next_batch_file)
            return

        self.template_payload_cache = payload
        self.template_version_cache = version
        self.template_path.set(ghost_url)
        self.version_value.set(str(version))
        self.template_status.set(
            f"Batch template ({rkg_recording_date(ghost_data[:rkg_base_length(ghost_data)]).isoformat()}): "
            f"{urlparse(ghost_url).path.rsplit('/', 1)[-1]}"
        )
        base_progress = (self.batch_index - 1) / self.batch_total
        self._set_progress(
            f"File {self.batch_index}/{self.batch_total}: creating CRKG from Chadsoft template…",
            base_progress + 0.7 / self.batch_total,
        )
        success = self._create(show_success=False)
        if success:
            self.batch_successes += 1
        else:
            self.batch_failures.append((source_path.name, self.last_create_error))
        self.root.after(10, self._process_next_batch_file)

    def _create(self, show_success: bool = True) -> bool:
        self.last_create_error = "Unknown error"
        try:
            base_progress = (self.batch_index - 1) / self.batch_total if self.batch_total else 0.0
            progress_span = 1.0 / self.batch_total if self.batch_total else 1.0

            def report_progress(message: str, fraction: float) -> None:
                if self.batch_total:
                    file_fraction = (
                        0.65 + 0.35 * fraction
                        if self.batch_fetch_template_value.get()
                        else fraction
                    )
                    self._set_progress(
                        f"File {self.batch_index}/{self.batch_total}: {message}",
                        base_progress + progress_span * file_fraction,
                    )
                else:
                    self._set_progress(message, fraction)

            report_progress("Validating input and save folder…", 0.02)
            input_path = Path(self.rkg_path.get())
            output_folder = Path(self.output_path.get())
            if not self.rkg_path.get():
                raise ValueError("Select the user's normal RKG file first.")
            if not self.output_path.get():
                raise ValueError("Choose a folder for the generated CRKG output.")
            if not output_folder.is_dir():
                raise ValueError("The selected save folder does not exist.")

            rkg_data = input_path.read_bytes()
            report_progress("Reading source RKG and template…", 0.1)
            version = int(self.version_value.get())
            template_payload = None
            if self.template_payload_cache is not None:
                template_payload = self.template_payload_cache
                if self.template_version_cache is not None and version != self.template_version_cache:
                    raise ValueError("The selected footer version must match the template version.")
            elif self.template_path.get():
                template_payload, template_version = ckgd_payload_from_template(
                    Path(self.template_path.get()).read_bytes()
                )
                if version != template_version:
                    raise ValueError("The selected footer version must match the template version.")

            sha1_text = self.sha1_value.get().strip().replace(" ", "")
            report_progress("Resolving track SHA1 and header fields…", 0.2)
            if sha1_text:
                try:
                    track_sha1 = bytes.fromhex(sha1_text)
                except ValueError as error:
                    raise ValueError("Track SHA1 must contain only hexadecimal characters.") from error
                if len(track_sha1) != 20:
                    raise ValueError("Track SHA1 must be exactly 40 hexadecimal characters.")
            elif template_payload is not None:
                track_sha1 = template_payload[field_slice(len(template_payload), 0x74, 20)]
            else:
                track_sha1 = bytes(20)

            try:
                shortcut = int(self.shortcut_value.get(), 0)
            except ValueError as error:
                raise ValueError("Shortcut definition must be a byte value (decimal or 0x-prefixed hex).") from error

            category = CATEGORY_OPTIONS[self.category_value.get()]
            source_disc_region = DISC_REGION_CODES[self.disc_region_value.get()]
            report_progress("Decoding mushroom-use inputs…", 0.3)
            if self.manual_mushroom_value.get():
                try:
                    mushroom_laps = tuple(int(variable.get(), 0) for variable in self.mushroom_lap_values)
                except ValueError as error:
                    raise ValueError("Mushroom-use laps must be integers from 0 to 5.") from error
                if any(not 0 <= lap <= 5 for lap in mushroom_laps):
                    raise ValueError("Mushroom-use laps must be integers from 0 to 5.")
            else:
                mushroom_laps = mushroom_usage_from_rkg(rkg_data, template_payload)
            player_id_text = self.player_id_value.get().strip().replace(" ", "")
            if player_id_text:
                try:
                    player_id = bytes.fromhex(player_id_text)
                except ValueError as error:
                    raise ValueError("Player ID must contain only hexadecimal characters.") from error
                if len(player_id) != 8:
                    raise ValueError("Player ID must be exactly 16 hexadecimal characters.")
            else:
                player_id = stable_player_id(rkg_data)

            flags = {name: variable.get() for name, variable in self.flag_values.items()}
            report_progress("Generating exact lap/finish timing and RTC timestamps…", 0.48)
            core_version_text = self.core_version_value.get().strip().replace(" ", "")
            if core_version_text:
                try:
                    core_version = bytes.fromhex(core_version_text)
                except ValueError as error:
                    raise ValueError("CTGP CORE version must be hexadecimal.") from error
                if len(core_version) != 4:
                    raise ValueError("CTGP CORE version must be exactly 8 hex characters.")
            else:
                core_version = None

            opaque_fields: dict[str, bytes] = {}
            for name, variable in self.opaque_field_values.items():
                raw_hex = variable.get().strip().replace(" ", "")
                if not raw_hex:
                    continue
                try:
                    opaque_fields[name] = bytes.fromhex(raw_hex)
                except ValueError as error:
                    raise ValueError(f"{name} must contain hexadecimal bytes only.") from error

            time_metadata = generate_time_metadata(rkg_data, template_payload)
            if self.manual_laps_value.get():
                try:
                    manual_laps = tuple(float(variable.get()) for variable in self.manual_lap_differences)
                except ValueError as error:
                    raise ValueError("Every manual lap correction must be a number in milliseconds.") from error
                if any(not math.isfinite(value) for value in manual_laps):
                    raise ValueError("Manual lap corrections must be finite numbers.")
                time_metadata = (
                    manual_laps,
                    time_metadata[1],
                    time_metadata[2],
                    time_metadata[3],
                    time_metadata[4],
                )
            if self.manual_finish_value.get():
                try:
                    manual_finish = float(self.finish_difference_value.get())
                except ValueError as error:
                    raise ValueError("Manual finish difference must be a number in milliseconds.") from error
                if not math.isfinite(manual_finish):
                    raise ValueError("Manual finish difference must be a finite number.")
                time_metadata = (
                    time_metadata[0],
                    manual_finish,
                    time_metadata[2],
                    time_metadata[3],
                    time_metadata[4],
                )
            if not self.random_rtc_value.get():
                try:
                    start_ticks = int(self.start_ticks_value.get(), 0)
                    end_ticks = int(self.end_ticks_value.get(), 0)
                    pause_ticks = int(self.pause_ticks_value.get(), 0)
                except ValueError as error:
                    raise ValueError("Manual RTC fields must be integer tick counts (decimal or 0x-prefixed hex).") from error
                if any(value < 0 or value >= 1 << 64 for value in (start_ticks, end_ticks, pause_ticks)):
                    raise ValueError("RTC tick counts must fit in an unsigned 64-bit value.")
                time_metadata = (
                    time_metadata[0],
                    time_metadata[1],
                    pause_ticks,
                    start_ticks,
                    end_ticks,
                )

            has_randomized_laps = any(value != 0.0 for value in time_metadata[0])
            if self.manual_finish_value.get():
                exact_target_finish_ms = (
                    packed_time_ms(rkg_data[0x04:0x07]) + time_metadata[1]
                )
            elif has_randomized_laps:
                exact_target_finish_ms = exact_lap_total_ms(
                    rkg_data, time_metadata[0]
                )
            else:
                exact_target_finish_ms = (
                    packed_time_ms(rkg_data[0x04:0x07]) + time_metadata[1]
                )

            # The RKG stores an integer-millisecond finish while CKGD stores
            # the sub-millisecond correction. Round the base time upward so
            # the inspector's ordinary RKG finish does not undercut the exact
            # lap sum, then express the exact correction relative to that base.
            rounded_finish_ms = max(
                packed_time_ms(rkg_data[0x04:0x07]),
                math.ceil(exact_target_finish_ms),
            )
            rkg_data = set_rkg_finish_time(rkg_data, rounded_finish_ms)
            finish_difference = struct.unpack(
                ">f", struct.pack(">f", exact_target_finish_ms - rounded_finish_ms)
            )[0]

            if self.random_rtc_value.get():
                duration_ticks = round(
                    exact_target_finish_ms * RTC_TICKS_PER_MILLISECOND
                )
                if duration_ticks < 0 or duration_ticks >= RTC_TICKS_PER_DAY:
                    raise ValueError("The generated finish duration cannot fit within the RKG date.")
                recording_day_start = (
                    (rkg_recording_date(rkg_data) - RTC_EPOCH).days
                    * RTC_TICKS_PER_DAY
                )
                latest_start = RTC_TICKS_PER_DAY - duration_ticks
                start_timestamp = min(
                    max(time_metadata[3], recording_day_start),
                    recording_day_start + latest_start,
                )
                end_timestamp = start_timestamp + duration_ticks
            else:
                start_timestamp = time_metadata[3]
                end_timestamp = time_metadata[4]
            time_metadata = (
                time_metadata[0],
                finish_difference,
                time_metadata[2],
                start_timestamp,
                end_timestamp,
            )
            generated_name = output_filename(rkg_data, time_metadata[1])
            output_path = output_folder / generated_name
            report_progress("Building and verifying the CKGD footer…", 0.68)
            protected_paths = {input_path.resolve()}
            if self.template_path.get():
                if self.template_payload_cache is None:
                    protected_paths.add(Path(self.template_path.get()).resolve())
            if output_path.resolve() in protected_paths:
                raise ValueError("The generated filename would overwrite the input or template file.")
            if output_path.exists():
                raise FileExistsError(
                    f"{generated_name} already exists in the selected folder. Choose another folder."
                )
            footer = build_footer(
                version,
                category,
                shortcut,
                track_sha1,
                mushroom_laps,
                player_id,
                source_disc_region,
                flags,
                tuple(variable.get() for variable in self.split_dubious_values),
                time_metadata,
                rkg_data,
                derive_finish_from_laps=not self.manual_finish_value.get(),
                template_payload=template_payload,
                core_version=core_version,
                opaque_fields=opaque_fields,
            )
            result = inject_rkg(rkg_data, footer)
            report_progress("Checking serialized CRCs and exact times…", 0.84)
            written_payload, _ = ckgd_payload_from_template(result)
            written_payload_length = len(written_payload)
            written_lap_differences = tuple(
                struct.unpack(
                    ">f",
                    written_payload[
                        field_slice(written_payload_length, 0x28 + lap_index * 4, 4)
                    ],
                )[0]
                for lap_index in range(10)
            )
            written_finish_difference = struct.unpack(
                ">f", written_payload[field_slice(written_payload_length, 0x68, 4)]
            )[0]
            exact_finish_ms = (
                packed_time_ms(rkg_data[0x04:0x07]) + written_finish_difference
            )
            if any(value != 0.0 for value in written_lap_differences):
                exact_lap_sum_ms = exact_lap_total_ms(rkg_data, written_lap_differences)
                if (
                    not self.manual_finish_value.get()
                    and abs(exact_finish_ms - exact_lap_sum_ms) > 0.0001
                ):
                    raise ValueError(
                        "Generated finish time does not equal the sum of the exact lap times."
                    )
            else:
                exact_lap_sum_ms = None
            report_progress(f"Saving {generated_name}…", 0.96)
            output_path.write_bytes(result)
            self.last_create_error = ""
            if show_success:
                self._set_progress("CRKG saved successfully.", 1.0)
                messagebox.showinfo(
                    "CRKG created",
                    f"Saved {output_path.name}\n\n"
                    f"Base RKG CRC-32 verified; final file CRC-32 written.\n"
                    f"Footer version: {version}; category: 0x{category:02X}.\n"
                    f"Mushroom laps: {'-'.join(map(str, mushroom_laps))}\n"
                    f"Player ID: {player_id.hex().upper()}\n"
                    f"Disc region: {self.disc_region_value.get()}\n"
                    f"Lap precision: "
                    f"{'manual lap values' if self.manual_laps_value.get() else 'randomized template lap values' if has_randomized_laps else 'lap differences zeroed; finish-only adjustment'}\n"
                    f"Exact finish time: {exact_finish_ms:.6f} ms "
                    f"(adjustment {written_finish_difference:.6f} ms)\n"
                    f"Exact lap sum: "
                    f"{f'{exact_lap_sum_ms:.6f} ms' if exact_lap_sum_ms is not None else 'lap precision disabled'}",
                    parent=self.root,
                )
            return True
        except (OSError, ValueError, KeyError) as error:
            self.last_create_error = str(error)
            if show_success:
                self._set_progress(f"Creation failed: {error}")
                messagebox.showerror("Could not create CRKG", str(error), parent=self.root)
            else:
                report_progress(f"Skipped {Path(self.rkg_path.get()).name}: {error}", base_progress + progress_span)
            return False


def main() -> None:
    root = tk.Tk()
    RkgInjectorApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()
