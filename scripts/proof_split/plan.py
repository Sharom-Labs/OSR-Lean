"""Turn a rule file and its layout into named parts."""

from __future__ import annotations

import re
from collections import Counter, defaultdict
from pathlib import Path

from .group_rules import (ACTIONS, FUNCTION, base_names, cut, described, groups, kinds_of, ranges,
                          seconds)
from .render import Part, render
from .source import LAYOUT, LONG, ROOT, RULE, SECONDS, File, Stop, key, read, uses

def rows_of(module: str, text: str) -> list[list[str]]:
    column = column_of(module)
    return [c for line in text.splitlines() if not line.startswith("#") and len(c := line.split("\t")) > 5 and c[column] == module]


def column_of(module: str) -> int:
    """The column of data/layout-v2.tsv that names such a module: the one of the statements, or the one of the proofs."""
    return 2 if module.rpartition(".")[2].startswith("Stated") else 3


def split_plan(path: Path, lines: int, shared_files: list[str], renamed: dict[str, str] = {}) -> tuple[File, list[Part], dict, list[str]]:
    module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
    text = path.read_text(encoding="utf-8")
    file, notes = read(text), []
    mine = rows_of(module, LAYOUT.read_text(encoding="utf-8"))
    names_of = defaultdict(set)
    for c in mine:
        names_of[key(c[0])].add(c[0].removeprefix("integration."))
    use, took = uses(file), seconds(module, file)
    for i in file.declarations:
        if (k := key(file.items[i].name)) and k not in names_of:   # its row names another file
            names_of[k].add(re.split(r"_(?:not_)?holds|\.|_[a-z]", file.items[i].name.rpartition("OSR.Rubi.")[2])[0])
    of, shared = groups(file, use, {key(c[0]) for c in mine})
    size = {k: sum(file.items[i].text.count("\n") + 2 for i in v) for k, v in of.items()}
    weight = {k: max(size[k] / (0.9 * lines), sum(took[i] for i in v) / SECONDS) for k, v in of.items()}
    family = {k: tuple(sorted({FUNCTION.sub("@", x) for n in names_of[k] for x in kinds_of(RULE.sub("", n, count=1))})) for k in of}
    chunks = cut(sorted(of), weight, shared, family)
    # parts whose rules use each other in both directions become one
    while True:
        at = {k: n for n, ks in enumerate(chunks) for k in ks}
        owner = {i: at[k] for k, v in of.items() for i in v}
        needs = {n: {owner[j] for i in of_part for j in reach(use, i) if j in owner} - {n}
                 for n, of_part in ((n, [i for k in ks for i in of[k]]) for n, ks in enumerate(chunks))}
        circle = next(((a, b) for a in needs for b in reach(needs, a) if a in reach(needs, b) and a != b), None)
        if not circle:
            break
        a, b = sorted(circle)
        chunks[a] = sorted(chunks[a] + chunks.pop(b))
    # a file named after a concept gives its name to its parts, unless the names of the rules say the same
    begin = "Stated" if path.stem.startswith("Stated") else "Proofs"
    concept = path.stem.removeprefix(begin) if not re.search(r"Rules?\d", path.stem) else ""
    if concept in ("Corrected", "OffCutSubstitution") and all(re.search("Corrected|AwayFromBranchCuts", n) for v in names_of.values() for n in v):
        concept = ""
    parts, taken = [], {p.stem for p in path.parent.glob("*.lean")} - {path.stem}
    for ks in chunks:
        rules = base_names(set().union(*(names_of[k] for k in ks)))
        what = described(rules)
        if len(ks) == 1 and len(rules) == 1:
            what = re.sub(r"(?:Nondegenerate|ListCopy)+$", "", RULE.sub("", rules[0], count=1))
        name = f"{begin}{concept}{ranges(ks)}{what}"
        name = renamed.get(name, name)
        if name in taken or name == path.stem:
            factors = [f for f, n in Counter(x for r in rules for x in set(re.split(r"Times(?=[A-Z])|Over(?=[A-Z])|" + "|".join(
                f"{a}(?![a-z]).*" for a in ACTIONS), RULE.sub("", r, count=1))) if x).most_common(1)]
            name = f"{begin}{concept}{ranges(ks)}With{factors[0]}"
        if name in taken:
            raise Stop(f"there is a file {name} already")
        taken.add(name)
        parts.append(Part(name, {i for k in ks for i in of[k]}, ks))
    # shared helpers: with their part if only one uses them
    left = set()
    for h, rules in shared.items():
        homes = {n for n, ks in enumerate(chunks) if rules & set(ks)}
        depends = {j for j in reach(use, h) if j not in shared}
        if len(homes) == 1:
            parts[homes.pop()].places.add(h)
        elif depends:
            home = next(n for n, p in enumerate(parts) if depends & p.places)
            parts[home].places.add(h)
            notes.append(f"{file.items[h].name} uses a rule, so it stays with it in {parts[home].name}")
        else:
            left.add(h)
    left |= {j for h in list(left) for j in reach(use, h) if key(file.items[j].name) is None}
    for p in parts:
        p.places -= left
    if left and not shared_files and all(file.items[h].name.rpartition(".")[2].startswith("provenanceFrom") for h in left):
        shared_files = [*shared_files, "Provenance|Where the rules of this section come from."]
    for spec in shared_files:
        name, about, *which = spec.split("|")
        chosen = left if not which else {h for h in left if any(file.items[h].name.endswith("." + w) for w in which[0].split(","))}
        if not chosen:
            raise Stop(f"--shared {name}: no helper is shared by several parts and still without a file")
        if (path.parent / "Lemmas" / f"{name}.lean").exists():
            raise Stop(f"Lemmas/{name}.lean exists")
        parts.insert(0, Part(f"Lemmas.{name}", chosen, about=about))
        left = left - chosen
    for p in [p for p in parts if sum(file.items[i].text.count("\n") + 2 for i in p.places) > LONG]:
        of_reals = lambda i: re.search(r"_holds_real(?:_|$)", file.items[i].name)  # noqa: E731
        first = {i for i in p.places if of_reals(i) and file.items[i].text.count("\n") > 50}
        first |= {j for i in list(first) for j in reach(use, i) if j in p.places}
        if first and first < p.places and not any(j in p.places - first for i in first for j in use[i]):
            parts.insert(parts.index(p), Part(f"{p.name}OverReals", first))
            p.places -= first
        else:
            notes.append(f"{p.name} is long, and its proofs over the reals don't stand apart")
    where = {i: n for n, p in enumerate(parts) for i in p.places}
    folder = module.rpartition(".")[0]
    for n, p in enumerate(parts):
        p.imports = sorted({f"{folder}.{parts[where[j]].name}" for i in p.places for j in use[i] if where.get(j, n) != n})
    return file, parts, {"use": use, "took": took, "left": left, "module": module}, notes


def reach(use: dict, start) -> set:
    seen, todo = set(), [start]
    while todo:
        for j in use.get(todo.pop(), ()):
            if j not in seen:
                seen.add(j)
                todo.append(j)
    return seen


# ------------------------------------------------------------------------------------------------------- writing


def show(path: Path, file: File, parts: list[Part], facts: dict, notes: list[str]) -> None:
    total = sum(facts["took"].values())
    print(f"{path.relative_to(ROOT)}: {path.read_text(encoding='utf-8').count(chr(10)):,} lines, {total:.0f} s in slow steps")
    for p in parts:
        n = render(file, parts, p).count("\n")
        took = sum(facts["took"][i] for i in p.places)
        print(f"  {n:5} lines {took:5.0f} s  {len(p.places):3} declarations  {p.name}"
              + (f"\n{'':20}imports {', '.join(m.rpartition('.')[2] for m in p.imports)}" if p.imports else ""))
    for n in notes:
        print(f"  note: {n}")
    for h in sorted(facts["left"]):
        users = [p.name for p in parts if any(h in facts["use"][i] for i in p.places)]
        print(f"  several parts use {file.items[h].name}: {', '.join(users)}")
    if facts["left"]:
        print('  give them a file: --shared "Name|What it is about."')
