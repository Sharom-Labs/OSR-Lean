"""Choose names and modules for the rules that still need statements."""

from __future__ import annotations

import collections
import json
import pathlib
import re
import rule_names
import status_inventory as si

from .config import GENERATOR, LAYOUT, RELEASE, ROOT


def section_digits(path: str) -> str:
    return si.split_section(path)[0].replace(".", "_")


def module_suffix(path: str) -> str:
    title = si.split_section(path)[1]
    word = re.match(r"[A-Za-z]+", title)
    return (word.group(0).lower()[:4]) if word else "old"


# --------------------------------------------------------------- planning

class Row:
    def __init__(self, data: dict, idx: int, row: dict):
        secs = data["sections"]
        self.idx = idx
        self.home = (row.get("k", "r"), secs[row["s"]]["path"], row["n"])
        self.alts = [(k, secs[s]["path"], n) for k, s, n in row.get("a", [])]
        self.status = (row["R"], row["C"])
        self.recs = [r["id"] for r in row.get("recs", [])]
        locs = [self.home] + self.alts
        named = [l for l in locs if l[0] in ("o", "l")]
        self.name_loc = named[0] if named else self.home
        self.home_old = bool(secs[row["s"]].get("old"))


def plan_names(rows: list[Row], dup_numbers: set[str], taken_ids: set[str], layout: list[list[str]]):
    stated, decls = {c[0] for c in layout}, {c[4] for c in layout}
    for r in rows:
        kind, path, n = r.name_loc
        number = si.split_section(path)[0]
        r.id = "integration." + rule_names.rule_name(number, n, kind == "r")
        if kind == "r":
            r.legacy = f"rubi@{RELEASE}:{path}.m:{n}"
            r.description = f"Rubi 4.17.3.0 {si.split_section(path)[0]} #{n}"
        else:
            r.legacy = f"rubi:{path}:{n}"
            r.description = f"RUBI {si.split_section(path)[0]} #{n}"
        if r.id in taken_ids:
            # another section (of the other numbering) has the same number
            r.id += "Of" + module_suffix(path).capitalize()
        if r.id in taken_ids:
            raise SystemExit(f"duplicate id {r.id} for {path}:{n}")
        taken_ids.add(r.id)
        r.locator = f"{path}.m#{n}"
        hkind, hpath, hn = r.home
        r.section = si.split_section(hpath)[0]
        r.ns = rule_names.section_module(r.section, r.home_old and r.section in dup_numbers)
        r.module = f"OSR.Rubi.Chapter{int(r.section.split('.')[0]):02}.{r.ns}"
        r.number = hn
        r.decl = r.id.removeprefix("integration.")
        if r.id not in stated and f"OSR.Rubi.{r.decl}" in decls:
            raise SystemExit(f"{r.id}: OSR.Rubi.{r.decl} is already in {LAYOUT.name}")


def load_tsv_index(tsv: pathlib.Path) -> dict:
    out = {}
    with tsv.open(encoding="utf-8") as f:
        header = f.readline().rstrip("\n").split("\t")
        col = {name: i for i, name in enumerate(header)}
        for line in f:
            c = line.rstrip("\n").split("\t")
            out[(c[col["section"]], int(c[col["rule"]]))] = (
                c[col["rubi_version"]], c[col["pattern"]], c[col["conditions"]], c[col["result"]])
    return out


def build_rows(export, report, rules, release_rules, extensions):
    data = si.build(export, report, rules, release_rules, {}, "", extensions)
    return data, [Row(data, i, r) for i, r in enumerate(data["rows"])]


def load_layout() -> list[list[str]]:
    lines = [l for l in LAYOUT.read_text(encoding="utf-8").splitlines() if l and not l.startswith("#")]
    return [l.split("\t") for l in lines[1:]]


def plan(export_dir: pathlib.Path):
    export = json.loads((export_dir / "integration.osr.json").read_text(encoding="utf-8"))
    report = json.loads((export_dir / "integration.report.json").read_text(encoding="utf-8"))
    rules = si.load_rules(ROOT / "data" / "rubi-rules.tsv")
    release_rules = si.load_rules(ROOT / "data" / "rubi-release-rules.tsv")
    extensions = si.load_extensions(export_dir)
    # Paths whose section number is used by two paths of the lists.
    nums = collections.defaultdict(set)
    for path, *_ in rules + release_rules:
        nums[si.split_section(path)[0]].add(path)
    dup_numbers = {n for n, ps in nums.items() if len(ps) > 1}
    data, rows = build_rows(export, report, rules, release_rules, extensions)
    own = re.compile(r"^(unsupported|not applicable) \(" + re.escape(GENERATOR))
    targets = [r for r, d in zip(rows, data["rows"]) if not r.recs and (
        all(x in ("ns", "nm") for x in r.status)
        or (r.status in (("x", "x"), ("na", "na")) and own.match(d.get("why", ""))))]
    layout = load_layout()
    plan_names(targets, dup_numbers, {r["id"] for r in export["rules"]}, layout)
    # Stated since the export was written: the layout has the rule.
    stated = {c[0] for c in layout}
    return [r for r in targets if r.id not in stated], layout
