"""Generate Mario Kart Wii country, region ID and globe position Gecko codes.

Flag code by Anarion: https://mariokartwii.com/showthread.php?tid=94
Globe code by Anarion: https://mariokartwii.com/showthread.php?tid=95
Region ID code by Anarion: https://mariokartwii.com/showthread.php?tid=93
"""

import json
import math
import threading
import tkinter as tk
from tkinter import filedialog, messagebox, ttk
import unicodedata
import urllib.parse
import urllib.request

import mkw_subregions
import mkw_flag

GAME_VERSIONS = {
    "1": ("NTSC-U (RMCE01)", "02426858", "004267E7", "0442785C"),
    "2": ("PAL (RMCP01)", "0242ABD8", "0042AB67", "0442BBDC"),
    "3": ("NTSC-J (RMCJ01)", "0242A558", "0042A4E7", "0442B55C"),
    "4": ("NTSC-K (RMCK01)", "02418BF8", "00418B87", "04419BFC"),
}

# Wii country IDs; the residence byte is selected separately.
COUNTRIES = {
    "Japan": 0x01,
    **dict(zip((
        "Anguilla", "Antigua and Barbuda", "Argentina", "Aruba", "Bahamas",
        "Barbados", "Belize", "Bolivia", "Brazil", "British Virgin Islands",
        "Canada", "Cayman Islands", "Chile", "Colombia", "Costa Rica",
        "Dominica", "Dominican Republic", "Ecuador", "El Salvador",
        "French Guiana", "Grenada", "Guadeloupe", "Guatemala", "Guyana",
        "Haiti", "Honduras", "Jamaica", "Martinique", "Mexico", "Montserrat",
        "Netherlands Antilles", "Nicaragua", "Panama", "Paraguay", "Peru",
        "St. Kitts and Nevis", "St. Lucia", "St. Vincent and the Grenadines",
        "Suriname", "Trinidad and Tobago", "Turks and Caicos Islands",
        "United States", "Uruguay", "U.S. Virgin Islands", "Venezuela",
    ), range(0x08, 0x35))),
    **dict(zip((
        "Albania", "Australia", "Austria", "Belgium", "Bosnia and Herzegovina",
        "Botswana", "Bulgaria", "Croatia", "Cyprus", "Czech Republic",
        "Denmark", "Estonia", "Finland", "France", "Germany", "Greece",
        "Hungary", "Iceland", "Ireland", "Italy", "Latvia", "Lesotho",
        "Liechtenstein", "Lithuania", "Luxembourg", "North Macedonia", "Malta",
        "Montenegro", "Mozambique", "Namibia", "Netherlands", "New Zealand",
        "Norway", "Poland", "Portugal", "Romania", "Russia", "Serbia",
        "Slovakia", "Slovenia", "South Africa", "Spain", "Eswatini", "Sweden",
        "Switzerland", "Turkey", "United Kingdom", "Zambia", "Zimbabwe",
        "Azerbaijan", "Mauritania", "Mali", "Niger", "Chad", "Sudan",
        "Eritrea", "Djibouti", "Somalia",
    ), range(0x40, 0x7A))),
    "Taiwan": 0x80,
    "South Korea": 0x88,
    "Hong Kong": 0x90,
    "Macao": 0x91,
    "Indonesia": 0x98,
    "Singapore": 0x99,
    "Thailand": 0x9A,
    "Philippines": 0x9B,
    "Malaysia": 0x9C,
    "China": 0xA0,
    "United Arab Emirates": 0xA8,
    "India": 0xA9,
    "Egypt": 0xAA,
    "Oman": 0xAB,
    "Qatar": 0xAC,
    "Kuwait": 0xAD,
    "Saudi Arabia": 0xAE,
    "Syria": 0xAF,
    "Bahrain": 0xB0,
    "Jordan": 0xB1,
}

# Additional entries and renamed countries from the supplied v1.2 region list.
COUNTRIES.pop("Netherlands Antilles")
COUNTRIES.pop("Czech Republic")
COUNTRIES.update({
    "Curaçao": 38,
    "Czechia": 73,
    **dict(zip(("Antarctica", "Caribbean Netherlands", "Falkland Islands",
                "Scotland", "Wales", "Sint Maarten"), range(2, 8), strict=True)),
    **dict(zip(("Armenia", "Belarus", "Georgia", "Kosovo", "Abkhazia", "Artsakh",
                "Northern Cyprus", "South Ossetia", "Transnistria", "Åland",
                "Faroe Islands"), range(53, 64), strict=True)),
    **dict(zip(("Andorra", "Gibraltar", "Guernsey", "Isle of Man", "Jersey",
                "Monaco"), range(122, 128), strict=True)),
    **dict(zip(("Cambodia", "Laos", "Mongolia", "Myanmar", "Nepal", "Vietnam",
                "North Korea"), range(129, 136), strict=True)),
    **dict(zip(("Bangladesh", "Bhutan", "Brunei", "Maldives", "Sri Lanka",
                "Timor-Leste", "British Indian Ocean Territory"), range(137, 144), strict=True)),
    **dict(zip(("Cook Islands", "Niue", "Norfolk Island", "Northern Mariana Islands",
                "American Samoa", "Guam"), range(146, 152), strict=True)),
    **dict(zip(("Saint Barthélemy", "Saint Martin", "Saint Pierre and Miquelon"),
               range(157, 160), strict=True)),
    **dict(zip(("Afghanistan", "Kazakhstan", "Kyrgyzstan", "Pakistan", "Tajikistan",
                "Turkmenistan", "Uzbekistan"), range(161, 168), strict=True)),
    **dict(zip(("Iran", "Iraq", "Israel", "Lebanon", "Palestine", "Yemen",
                "San Marino", "Vatican City", "Bermuda", "French Polynesia",
                "Réunion", "Mayotte", "New Caledonia", "Wallis and Futuna"),
               range(178, 192), strict=True)),
    **dict(zip(("Nigeria", "Angola", "Ghana", "Togo", "Benin", "Burkina Faso",
                "Côte d'Ivoire", "Liberia", "Sierra Leone", "Guinea", "Guinea-Bissau",
                "Senegal", "The Gambia", "Cape Verde",
                "Saint Helena, Ascension and Tristan da Cunha", "Moldova", "Ukraine",
                "Cameroon", "Central African Republic", "Democratic Republic of the Congo",
                "Republic of the Congo", "Equatorial Guinea", "Gabon",
                "São Tomé and Príncipe", "Algeria", "Ethiopia", "Libya", "Morocco",
                "South Sudan", "Tunisia", "Sahrawi Arab Democratic Republic", "Cuba",
                "Burundi", "Comoros", "Kenya", "Madagascar", "Malawi", "Mauritius",
                "Rwanda", "Seychelles", "Tanzania", "Uganda",
                "French Southern and Antarctic Lands", "Pitcairn Islands",
                "British Antarctic Territory", "South Georgia and the South Sandwich Islands",
                "Federated States of Micronesia", "Fiji", "Kiribati", "Marshall Islands",
                "Nauru", "Palau", "Papua New Guinea", "Samoa", "Solomon Islands",
                "Tokelau", "Tonga", "Tuvalu", "Vanuatu", "Christmas Island",
                "Cocos (Keeling) Islands", "Puerto Rico", "Greenland"),
               range(192, 255), strict=True)),
})


def make_code(version, country, residence, globe):
    """Return the three Gecko lines, with the supplied fixed region ID of 1."""
    if not 0 <= country <= 0xFF or not 0 <= residence <= 0xFF:
        raise ValueError("Country and residence must fit in one byte.")
    if not 0 <= globe <= 0xFFFFFFFF:
        raise ValueError("Globe position must fit in four bytes.")
    _, flag_address, region_address, globe_address = version
    lines = [f"{flag_address} 0000{country:02X}{residence:02X}",
             f"{region_address} 00000001",
             f"{globe_address} {globe:08X}"]
    return "\n".join(lines)


def parse_hex(text, digits, label):
    text = text.strip().removeprefix("0x").removeprefix("0X")
    if not 1 <= len(text) <= digits or any(c not in "0123456789abcdefABCDEF" for c in text):
        raise ValueError(f"{label} must contain 1–{digits} hexadecimal digits.")
    return int(text, 16)


def globe_from_coordinates(latitude, longitude):
    """Approximate signed 16-bit latitude and longitude, not Nintendo's exact conversion."""
    if not math.isfinite(latitude) or not -90 <= latitude <= 90:
        raise ValueError("Latitude must be between -90 and 90 degrees.")
    if not math.isfinite(longitude) or not -180 <= longitude <= 180:
        raise ValueError("Longitude must be between -180 and 180 degrees.")
    lat = round(latitude * 32768 / 180) & 0xFFFF
    lon = round(longitude * 32768 / 180) & 0xFFFF
    return (lat << 16) | lon


def search_key(text):
    """Normalize country names so searches do not require accent marks."""
    return "".join(c for c in unicodedata.normalize("NFKD", text.casefold())
                   if not unicodedata.combining(c))


class RegionApp(tk.Tk):
    MANUAL = "Manual hexadecimal ID"

    def __init__(self):
        super().__init__()
        self.title("Mario Kart Wii • Country Code Creator")
        self.geometry("850x920")
        self.minsize(760, 820)
        self.subregions = {}
        self.subregion_choices = {}
        self.country_var = tk.StringVar(value="United States")
        self.country_search_var = tk.StringVar()
        self.country_results_var = tk.StringVar()
        self.flag_details_var = tk.StringVar()
        self.flag_status_var = tk.StringVar()
        self.flag_folder = mkw_flag.DEFAULT_FLAGS
        self.flag_image = None
        self.game_var = tk.StringVar(value=GAME_VERSIONS["1"][0])
        self.sub_var = tk.StringVar(value=self.MANUAL)
        self.manual_var = tk.StringVar(value="01")
        self.mode_var = tk.StringVar(value="hex")
        self.globe_var = tk.StringVar()
        self.latitude_var = tk.StringVar(value="0")
        self.longitude_var = tk.StringVar(value="0")
        self.status_var = tk.StringVar(value="Loading RKG Inspector subdivision data…")
        self.location_var = tk.StringVar(value="No location searched. Coordinates are approximate.")
        self._build_ui()
        for variable in (self.country_var, self.game_var, self.sub_var, self.manual_var,
                         self.mode_var, self.globe_var, self.latitude_var, self.longitude_var):
            variable.trace_add("write", self._invalidate_output)
        self.country_search_var.trace_add("write", self.filter_countries)
        self.sub_var.trace_add("write", self.update_flag_details)
        self.manual_var.trace_add("write", self.update_flag_details)
        self.filter_countries()
        self.update_flag_preview()
        self.after(100, self.load_subdivision_data)

    def _invalidate_output(self, *_):
        self.output.delete("1.0", "end")

    def _build_ui(self):
        style = ttk.Style(self)
        if "vista" in style.theme_names():
            style.theme_use("vista")
        style.configure("Title.TLabel", font=("Segoe UI", 18, "bold"))
        style.configure("Subtitle.TLabel", font=("Segoe UI", 10))
        container = ttk.Frame(self, padding=18)
        container.pack(fill="both", expand=True)
        container.columnconfigure(1, weight=1)
        ttk.Label(container, text="Country Code Creator", style="Title.TLabel").grid(row=0, column=0, columnspan=3, sticky="w")
        ttk.Label(container, text="Mario Kart Wii  •  Extended Regions v1.2", style="Subtitle.TLabel").grid(row=1, column=0, columnspan=3, sticky="w", pady=(0, 12))

        ttk.Label(container, text="Game release").grid(row=2, column=0, sticky="w", pady=4)
        ttk.Combobox(container, textvariable=self.game_var, values=[v[0] for v in GAME_VERSIONS.values()], state="readonly").grid(row=2, column=1, columnspan=2, sticky="ew", pady=4)
        ttk.Label(container, text="Search country").grid(row=3, column=0, sticky="nw", pady=4)
        selector = ttk.Frame(container)
        selector.grid(row=3, column=1, columnspan=2, sticky="ew", pady=4)
        selector.columnconfigure(0, weight=1)
        search_entry = ttk.Entry(selector, textvariable=self.country_search_var)
        search_entry.grid(row=0, column=0, columnspan=2, sticky="ew")
        search_entry.bind("<Return>", self.select_first_result)
        ttk.Label(selector, textvariable=self.country_results_var).grid(row=1, column=0, columnspan=2, sticky="w")
        self.country_list = tk.Listbox(selector, height=4, exportselection=False)
        self.country_list.grid(row=2, column=0, sticky="ew")
        scroll = ttk.Scrollbar(selector, orient="vertical", command=self.country_list.yview)
        scroll.grid(row=2, column=1, sticky="ns")
        self.country_list.configure(yscrollcommand=scroll.set)
        self.country_list.bind("<<ListboxSelect>>", self.select_country)
        preview = ttk.Frame(selector, padding=(12, 0, 0, 0))
        preview.grid(row=0, column=2, rowspan=3, sticky="n")
        self.flag_label = ttk.Label(preview, text="Flag unavailable", anchor="center")
        self.flag_label.pack()
        ttk.Label(preview, textvariable=self.flag_details_var, wraplength=220, justify="center").pack(pady=(4, 0))
        ttk.Label(preview, textvariable=self.flag_status_var, wraplength=220, justify="center").pack()
        ttk.Button(preview, text="Choose flag folder…", command=self.choose_flag_folder).pack(pady=(3, 0))
        ttk.Label(container, text="State / province").grid(row=4, column=0, sticky="w", pady=4)
        self.sub_box = ttk.Combobox(container, textvariable=self.sub_var, state="readonly", values=[self.MANUAL])
        self.sub_box.grid(row=4, column=1, columnspan=2, sticky="ew", pady=4)
        self.sub_box.bind("<<ComboboxSelected>>", self.update_manual_state)
        ttk.Label(container, text="Manual ID (hex)").grid(row=5, column=0, sticky="w", pady=4)
        self.manual_entry = ttk.Entry(container, textvariable=self.manual_var, width=12)
        self.manual_entry.grid(row=5, column=1, sticky="w", pady=4)
        ttk.Button(container, text="Retry data download", command=self.load_subdivision_data).grid(row=5, column=2, sticky="e")
        ttk.Label(container, textvariable=self.status_var, wraplength=700).grid(row=6, column=0, columnspan=3, sticky="w", pady=(2, 8))

        geo = ttk.LabelFrame(container, text="Globe position", padding=10)
        geo.grid(row=7, column=0, columnspan=3, sticky="ew", pady=(0, 10))
        geo.columnconfigure(1, weight=1)
        ttk.Radiobutton(geo, text="Exact hex", variable=self.mode_var, value="hex").grid(row=0, column=0, sticky="w")
        ttk.Entry(geo, textvariable=self.globe_var, width=18).grid(row=0, column=1, sticky="w", padx=8)
        ttk.Radiobutton(geo, text="Approximate coordinates", variable=self.mode_var, value="coordinates").grid(row=1, column=0, sticky="w", pady=6)
        coords = ttk.Frame(geo)
        coords.grid(row=1, column=1, sticky="w", padx=8)
        ttk.Label(coords, text="Latitude").pack(side="left")
        ttk.Entry(coords, textvariable=self.latitude_var, width=11).pack(side="left", padx=(5, 12))
        ttk.Label(coords, text="Longitude").pack(side="left")
        ttk.Entry(coords, textvariable=self.longitude_var, width=11).pack(side="left", padx=5)
        self.search_button = ttk.Button(geo, text="Find selected location online", command=self.find_location)
        self.search_button.grid(row=2, column=0, columnspan=2, sticky="w", pady=(3, 0))
        ttk.Label(geo, textvariable=self.location_var, wraplength=675).grid(row=3, column=0, columnspan=2, sticky="w", pady=(4, 0))

        actions = ttk.Frame(container)
        actions.grid(row=8, column=0, columnspan=3, sticky="ew")
        ttk.Button(actions, text="Generate code", command=self.generate).pack(side="left", padx=(0, 8))
        ttk.Button(actions, text="Copy code", command=self.copy_code).pack(side="left")
        self.output = tk.Text(container, height=4, font=("Consolas", 13), wrap="none")
        self.output.grid(row=9, column=0, columnspan=3, sticky="nsew", pady=8)
        container.rowconfigure(9, weight=1)
        ttk.Label(container, text="Region ID is fixed to 1 (Americas), as in the supplied base. Changing it may trigger a save-data reset prompt; back up your save. Enable flag display before connecting. Extended country flags require the Extended Regions mod.", wraplength=700).grid(row=10, column=0, columnspan=3, sticky="w")

    def load_subdivision_data(self):
        self.status_var.set("Downloading Inspector subdivision data (internet required)…")
        def worker():
            try:
                result = mkw_subregions.load_subregions()
            except Exception as exc:
                self.after(0, lambda error=str(exc): self.status_var.set(f"Subdivision download failed: {error}. Use manual ID or retry."))
                return
            self.after(0, lambda: self._data_loaded(result))
        threading.Thread(target=worker, daemon=True).start()

    def _data_loaded(self, result):
        self.subregions = result
        self.status_var.set("Inspector data loaded. Older-source entries are inherited candidates, not independently verified for v1.2.")
        self.update_subregions()

    def filter_countries(self, *_):
        query = search_key(self.country_search_var.get().strip())
        names = [name for name in sorted(COUNTRIES, key=str.casefold) if query in search_key(name)]
        self.country_list.delete(0, "end")
        for name in names:
            self.country_list.insert("end", name)
        if self.country_var.get() in names:
            index = names.index(self.country_var.get())
            self.country_list.selection_set(index)
            self.country_list.see(index)
        self.country_results_var.set(f"{len(names)} matches • Selected: {self.country_var.get()}")

    def select_first_result(self, event=None):
        if self.country_list.size():
            self.country_list.selection_clear(0, "end")
            self.country_list.selection_set(0)
            self.country_list.see(0)
            self.select_country()
        return "break"

    def select_country(self, event=None):
        selection = self.country_list.curselection()
        if not selection:
            return
        name = self.country_list.get(selection[0])
        if name != self.country_var.get():
            self.country_var.set(name)
            self.update_subregions()
            self.update_flag_preview()
        self.country_results_var.set(f"{self.country_list.size()} matches • Selected: {name}")

    def choose_flag_folder(self):
        folder = filedialog.askdirectory(title="Select the Extended Regions v1.2 tpls folder", parent=self)
        if folder:
            self.flag_folder = folder
            self.update_flag_preview()

    def update_flag_details(self, *_):
        name = self.country_var.get()
        country_id = COUNTRIES.get(name)
        if country_id is None:
            self.flag_details_var.set("No country selected")
            return
        try:
            sub_id, sub_name = self.selected_subregion()
            sub_label = f"{sub_name or 'Manual'} (0x{sub_id:02X})"
        except ValueError:
            sub_label = "Invalid subdivision ID"
        self.flag_details_var.set(f"{name} • ID {country_id} (0x{country_id:02X})\n{sub_label}")

    def update_flag_preview(self):
        self.update_flag_details()
        try:
            ppm = mkw_flag.load_flag(self.flag_folder, COUNTRIES[self.country_var.get()])
            self.flag_image = tk.PhotoImage(data=ppm, format="PPM").zoom(3, 3)
            self.flag_label.configure(image=self.flag_image, text="")
            self.flag_status_var.set("Extended Regions v1.2 texture")
        except (OSError, ValueError, tk.TclError) as exc:
            self.flag_image = None
            self.flag_label.configure(image="", text="Flag preview unavailable")
            self.flag_status_var.set(f"Choose the v1.2 tpls folder. {exc}")

    def update_subregions(self, event=None):
        country_id = COUNTRIES[self.country_var.get()]
        choices = self.subregions.get(country_id, [])
        self.subregion_choices = {
            f"{name}  (0x{value:02X}, {version})": (value, name)
            for value, name, version in choices
        }
        labels = list(self.subregion_choices)
        self.sub_box.configure(values=labels + [self.MANUAL])
        self.sub_var.set(labels[0] if labels else self.MANUAL)
        self.update_manual_state()
        self.location_var.set("Country or subdivision changed. Search again to update coordinates.")

    def update_manual_state(self, event=None):
        self.manual_entry.configure(state="normal" if self.sub_var.get() == self.MANUAL else "disabled")

    def selected_subregion(self):
        if self.sub_var.get() == self.MANUAL:
            return parse_hex(self.manual_var.get(), 2, "State/province ID"), None
        if self.sub_var.get() not in self.subregion_choices:
            raise ValueError("Select a state/province or choose manual ID.")
        return self.subregion_choices[self.sub_var.get()]

    def generate(self):
        self.output.delete("1.0", "end")
        try:
            version = next(v for v in GAME_VERSIONS.values() if v[0] == self.game_var.get())
            country = COUNTRIES[self.country_var.get()]
            residence, _ = self.selected_subregion()
            if self.mode_var.get() == "hex":
                globe = parse_hex(self.globe_var.get(), 8, "Globe position")
            else:
                try:
                    latitude, longitude = float(self.latitude_var.get()), float(self.longitude_var.get())
                except ValueError:
                    raise ValueError("Enter numeric latitude and longitude.") from None
                globe = globe_from_coordinates(latitude, longitude)
            code = make_code(version, country, residence, globe)
        except (ValueError, KeyError, StopIteration) as exc:
            messagebox.showerror("Invalid selection", str(exc) or "Choose a valid game and country.", parent=self)
            return
        self.output.insert("1.0", code)

    def copy_code(self):
        code = self.output.get("1.0", "end-1c")
        if not code:
            messagebox.showinfo("No code", "Generate a code first.", parent=self)
            return
        self.clipboard_clear()
        self.clipboard_append(code)
        self.update()

    def find_location(self):
        try:
            _, subregion = self.selected_subregion()
        except ValueError as exc:
            messagebox.showerror("Invalid selection", str(exc), parent=self)
            return
        country = self.country_var.get()
        query = f"{subregion}, {country}" if subregion and subregion != "Default" else country
        if not messagebox.askyesno("Online location search", f"Send '{query}' to OpenStreetMap Nominatim?\n\nThe result is approximate and may refer to a different place. Verify it before use.", parent=self):
            return
        self.search_button.configure(state="disabled")
        self.location_var.set(f"Searching OpenStreetMap for {query}…")
        def worker():
            try:
                url = "https://nominatim.openstreetmap.org/search?" + urllib.parse.urlencode({"q": query, "format": "jsonv2", "limit": 1})
                request = urllib.request.Request(url, headers={"User-Agent": "MKW-Region-Code-Creator/1.0"})
                with urllib.request.urlopen(request, timeout=15) as response:
                    results = json.load(response)
                if not results:
                    raise ValueError("No matching location found.")
                item = results[0]
                latitude, longitude = float(item["lat"]), float(item["lon"])
                globe_from_coordinates(latitude, longitude)
                self.after(0, lambda: self._location_found(query, item["display_name"], latitude, longitude))
            except Exception as exc:
                self.after(0, lambda error=str(exc): self._location_failed(error))
        threading.Thread(target=worker, daemon=True).start()

    def _location_found(self, query, name, latitude, longitude):
        self.search_button.configure(state="normal")
        current_sub = self.subregion_choices.get(self.sub_var.get(), (None, None))[1]
        current_query = f"{current_sub}, {self.country_var.get()}" if current_sub and current_sub != "Default" else self.country_var.get()
        if query != current_query:
            self.location_var.set("Selection changed during search; result discarded.")
            return
        self.latitude_var.set(str(latitude))
        self.longitude_var.set(str(longitude))
        self.mode_var.set("coordinates")
        self.location_var.set(f"OpenStreetMap result (check match): {name}")

    def _location_failed(self, error):
        self.search_button.configure(state="normal")
        self.location_var.set(f"Location search failed: {error}")


def main():
    RegionApp().mainloop()


if __name__ == "__main__":
    main()