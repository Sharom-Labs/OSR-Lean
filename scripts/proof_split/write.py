"""Write planned parts and keep layout, claims and file tables in sync."""

from __future__ import annotations

import re
import subprocess
from pathlib import Path

from .plan import reach
from .render import Part, render, without_sorry
from .source import CLAIMS, FILES, IMPORT, LAYOUT, ROOT, File, Stop, key, read, uses

def split(path: Path, file: File, parts: list[Part], module: str) -> list[Path]:
    folder, written = module.rpartition(".")[0], []
    texts = {p.name: without_sorry(render(file, parts, p))[0] for p in parts}
    public = {file.items[i].name for p in parts for i in p.places if re.search(r"^\s*(?:@\[[^\]]*\]\s*)?private\b", file.items[i].code, re.M)
              and any(q is not p and i in {j for k in q.places for j in uses_cache[module][k]} for q in parts)}
    for p in parts:
        text = texts[p.name]
        for name in public:   # a helper that another part uses can't be private
            text = re.sub(rf"^private (?=(?:theorem|lemma|def|noncomputable def) {re.escape(name.removeprefix('OSR.Rubi.'))}\b)", "", text, flags=re.M)
        target = path.parent / (p.name.replace(".", "/") + ".lean")
        target.parent.mkdir(exist_ok=True)
        target.write_text(text, encoding="utf-8")
        written.append(target)
    path.unlink()
    for name in sorted(public):
        print(f"  {name} was private and is public now")
    # data/layout-v2.tsv
    home = {k: f"{folder}.{p.name}" for p in parts for k in p.keys}
    out = []
    for line in LAYOUT.read_text(encoding="utf-8").split("\n"):
        c = line.split("\t")
        for n in (2, 3):   # a variant can be stated in the file with its proofs
            if len(c) > 5 and c[n] == module:
                c[n] = home[key(c[0])]
        out.append("\t".join(c))
    LAYOUT.write_text("\n".join(out), encoding="utf-8")
    # data/claims.tsv and data/names/files.tsv: a line for each part
    proofs = [f"{folder}.{p.name}" for p in parts if not p.about]
    repeat(CLAIMS, 0, module.removeprefix("OSR.Rubi."), [m.removeprefix("OSR.Rubi.") for m in proofs])
    repeat(FILES, 1, str(path.relative_to(ROOT)), [m.replace(".", "/") + ".lean" for m in proofs])
    # imports
    declared = {p.name: {file.items[i].name for i in p.places} for p in parts}
    for other in [*(ROOT / "OSR").rglob("*.lean"), *(ROOT / "OSRTest").rglob("*.lean"), *(ROOT / "OSRExport").rglob("*.lean")]:
        text = other.read_text(encoding="utf-8")
        if other in written or "Generated" in other.parts or module not in text:
            continue
        words = set(re.findall(r"[\w'?!]+", IMPORT.sub("", text)))

        def lines_for(m: re.Match) -> str:
            if m[2] != module:
                return m[0]
            named = [n for n, names in declared.items() if any(x.rpartition(".")[2] in words for x in names)]
            return "\n".join(f"{m[1]}{folder}.{n}{m[3]}" for n in named or declared)
        new = IMPORT.sub(lines_for, text)
        seen: set[str] = set()   # two old modules can lead to the same import
        new = "\n".join(l for l in new.split("\n") if not (IMPORT.match(l) and (l in seen or seen.add(l))))
        if new != text:
            other.write_text(new, encoding="utf-8")
            print(f"  imports changed: {other.relative_to(ROOT)}")
    left = subprocess.run(["git", "grep", "-lE", re.escape(module).replace(r"\.", "[./]") + r"(\.lean)?($|[^A-Za-z0-9_])"],
                          cwd=ROOT, capture_output=True, text=True).stdout.split()
    if left := [f for f in left if (ROOT / f).exists()]:
        print(f"  still named in: {', '.join(left)}")
    return written


uses_cache: dict[str, dict[int, set[int]]] = {}


def names(code: str, inside: set[str], full: str) -> bool:
    """Whether the code can mean this declaration: `FieldInterpretation.real` is not `DerivativeLaws.real`,
    and `real` alone is that only in the namespace `DerivativeLaws`.  `inside`: the namespaces around the code, and open ones."""
    parent, _, last = full.rpartition(".")
    for m in re.finditer(rf"(?<![\w']){re.escape(last)}(?![\w'?!])", code):
        q = re.search(r"[\w'?!.]*$", code[:m.start()])[0].removeprefix("_root_.")
        # `h.last`, `(f x).last`, `.last`: what it is about decides; `Namespace.last`: the namespace does
        if parent in inside if not q else not re.match("[A-Z][a-z]", q) or f".{parent}.".endswith(f".{q}"):
            return True
    return False


def split_by_plan(plan: Path) -> list[Path]:
    """Write the parts that a plan names.  Each declaration of the file has to be in one of them."""
    first, *lines = [l for l in plan.read_text(encoding="utf-8").splitlines() if l.strip()]
    path = ROOT / first.removeprefix("= ").strip()
    file = read(path.read_text(encoding="utf-8"))
    library = path.relative_to(ROOT).parts[0]
    parts, where = [], {}
    opened = {n for x in file.items if x.kind == "context" and x.code.lstrip().startswith("open") for n in x.code.split()[1:]}
    around = lambda n: {n[:k] for k, c in enumerate(n) if c == "."}  # noqa: E731
    use = {i: {j for j in js if names(file.items[i].code, opened | around(file.items[i].name), file.items[j].name)}
           for i, js in uses(file).items()}
    for line in lines:
        if not line.startswith(" "):
            name, about = (x.strip() for x in line.split("|"))
            if (ROOT / library / f"{name}.lean").exists():
                raise Stop(f"{name} exists")
            parts.append(Part(name.replace("/", "."), set(), about=about))
            continue
        for word in line.split():
            found = [i for i in file.declarations if f".{file.items[i].name}".endswith(f".{word}")]
            found = [i for i in found if file.items[i].name.count(".") == min(file.items[j].name.count(".") for j in found)]
            if len(found) != 1 or found[0] in where:
                raise Stop(f"{word}: " + ("in two parts" if len(found) == 1 else f"{len(found)} declarations have this name"))
            where[found[0]] = parts[-1]
            parts[-1].places.add(found[0])
    if left := [file.items[i].name for i in file.declarations if i not in where]:
        raise Stop(f"in no part: {', '.join(left)}")
    for p in parts:
        p.imports = sorted({f"{library}.{where[j].name}" for i in p.places for j in use[i] if where[j] is not p})
    needs = {p.name: {m.removeprefix(f"{library}.") for m in p.imports} for p in parts}
    if circle := [n for n in needs if n in reach(needs, n)]:
        raise Stop(f"parts that need each other: {', '.join(circle)}")
    heading = next((x.text for x in file.items if x.kind == "heading"), None)
    written = []
    for p in parts:
        text = render(file, parts, p)
        if heading and heading in text:
            text = text.replace(heading, f"/-! # {p.about} -/")
        elif p.about not in text:   # below the last import, and above the first command
            text = re.sub(r"(\n@\[expose\] public section\n(?:noncomputable section\n)?)", lambda m: f"{m[1]}\n/-! # {p.about} -/\n", text, count=1)
        target = ROOT / library / (p.name.replace(".", "/") + ".lean")
        target.parent.mkdir(exist_ok=True)
        target.write_text(text, encoding="utf-8")
        written.append(target)
    path.unlink()
    repeat(FILES, 1, str(path.relative_to(ROOT)), [str(x.relative_to(ROOT)) for x in written])
    return written


def repeat(table: Path, column: int, old: str, new: list[str]) -> None:
    out = []
    for line in table.read_text(encoding="utf-8").split("\n"):
        c = line.split("\t")
        out += ["\t".join([*c[:column], n, *c[column + 1:]]) for n in new] if len(c) > column and c[column] == old else [line]
    table.write_text("\n".join(out), encoding="utf-8")
