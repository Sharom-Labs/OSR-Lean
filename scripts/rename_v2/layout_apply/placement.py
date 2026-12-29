"""Place and name declarations in the new layout."""

from __future__ import annotations

import collections
import re
from dataclasses import dataclass, field

from .cycles import cycles
from .references import private_old
from .source import CATALOGUE_NAME, ROOT, decl_text

# ---------------------------------------------------------------- plan

@dataclass
class Placement:
    module: str
    name: str
    kind: str  # theorem, rule, helper, keep, drop


def load_renames():
    ren = {}
    for line in (ROOT / "data" / "rename-v2.tsv").read_text().splitlines():
        if line.startswith("#") or not line.strip():
            continue
        old, new, oldmod, newmod, kind = line.split("\t")
        ren[old] = (new, newmod, kind)
    return ren


def section_of(module: str) -> str | None:
    m = re.match(r"OSR\.Rubi\.C\d+\.(S[\w]+)\.", module + ".")
    return m.group(1) if m else None


def chapter_of(module: str) -> str | None:
    m = re.match(r"OSR\.Rubi\.(C\d+)\.", module)
    return m.group(1) if m else None


def section_parts(sec: str) -> list[str]:
    return sec[1:].removesuffix("List").split("_")


def lca_lemmas(modules: set[str]) -> str | None:
    secs = [section_of(m) for m in modules]
    if any(s is None for s in secs):
        return None
    chapters = {chapter_of(m) for m in modules}
    if len(chapters) != 1:
        return None
    parts = [section_parts(s) for s in secs]
    common = []
    for xs in zip(*parts):
        if len(set(xs)) == 1:
            common.append(xs[0])
        else:
            break
    if not common:
        return None
    ch = chapters.pop()
    same = len(set(secs)) == 1
    sec = secs[0] if same else "S" + "_".join(common)
    return f"OSR.Rubi.{ch}.{sec}.Lemmas"


def short(name: str) -> str:
    if name.startswith("_private."):
        name = name.split(".0.", 1)[1]
    return name.rsplit(".", 1)[-1]



def load_layout():
    rows = {}
    for line in (ROOT / "data" / "layout-v2.tsv").read_text().splitlines():
        if line.startswith(("#", "id\t")) or not line.strip():
            continue
        cols = line.split("\t")
        rows[cols[4]] = cols
    return rows


VARIANT_DEF = re.compile(r":\s*(?:OSR\.)?(?:Calculus\.)?CRule\s*:=\s*\{\s*[\w.']+\s+with|"
                         r"id\s*:=\s*[\w.']+\.id\s*\+\+")


def plan(decls, renames, sources):
    """Placement of every declaration of the modules that move."""
    layout = load_layout()
    moving = {decls[n].module for n in renames if n in decls}
    # a library module that imports a moving one (transitively) moves too: what it holds
    # are helpers, catalogue lists and records, placed like the rest
    imports = {m: re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", src.text, re.M)
               for m, src in sources.items()}
    changed = True
    while changed:
        changed = False
        for m, ims in imports.items():
            if m not in moving and m.startswith("OSR.") and any(i in moving for i in ims):
                moving.add(m)
                changed = True
    place: dict[str, Placement] = {}
    for n, (new, newmod, kind) in renames.items():
        if n not in decls:
            continue
        if kind == "rule":
            text = decl_text(sources[decls[n].module], decls[n])
            last = new.rsplit(".", 1)[-1].lower()
            if (VARIANT_DEF.search(text) or "nondegenerate" in last or "corrected" in last) \
                    and new in layout:
                place[n] = Placement(layout[new][3], new, "variant")
            else:
                place[n] = Placement(newmod, new, "rule")
        else:
            place[n] = Placement(newmod, new, kind)
    helpers = [n for n, d in decls.items() if d.module in moving and n not in place]
    order = topo_users_first(helpers, decls)
    fixed: dict[str, str] = {}

    dropped = {n for n in helpers if CATALOGUE_NAME.search("." + short(n))}
    grow = True
    while grow:
        grow = False
        for n in helpers:
            if n not in dropped and any(u in dropped or (place.get(u) and place[u].kind == "drop")
                                        for u in decls[n].uses):
                dropped.add(n)
                grow = True

    def place_helpers():
        pending = []
        for n in order:
            d = decls[n]
            if n in dropped or n.split(".")[-1].startswith("_aux_") or \
                n.split(".")[-1] == "_example":
                place[n] = Placement("", n, "drop")
                continue
            if n in fixed:
                place[n] = Placement(fixed[n], "", "helper")
                continue
            targets, keep = set(), False
            for u in d.used_by:
                pu = place.get(u)
                if pu is None:
                    keep = True
                    continue
                if pu.kind != "drop":
                    targets.add(pu.module)
            if keep:
                target = "OSR.Toolkit." + d.module.split(".")[-1]
            elif len(targets) == 1:
                target = next(iter(targets))
            elif targets:
                target = lca_lemmas(targets) or ("OSR.Toolkit." + d.module.split(".")[-1])
            else:
                pending.append(n)
                continue
            place[n] = Placement(target, "", "helper")
        return pending

    pending = place_helpers()
    counts = collections.defaultdict(collections.Counter)
    for n, p in place.items():
        if p.kind in ("theorem", "variant", "helper") and n in decls:
            counts[decls[n].module][p.module] += 1
    for n in pending:
        mod = decls[n].module
        c = counts.get(mod)
        fixed[n] = c.most_common(1)[0][0] if c else "OSR.Toolkit." + mod.split(".")[-1]
    for n in order:
        place.pop(n, None)
    assert not place_helpers()
    # What a statement uses is a definition the statements need: it goes, with everything it
    # uses, to a statement support module, which imports no proofs.
    work = [n for n, p in place.items() if p.module.endswith(".Stated")]
    seen = set(work)
    while work:
        n = work.pop()
        for u in decls[n].uses:
            p = place.get(u)
            if p is None or p.kind != "helper" or u in seen:
                continue
            seen.add(u)
            if not p.module.endswith(".Stated"):
                p.module = "OSR.Toolkit.Statements." + decls[u].module.split(".")[-1]
            work.append(u)
    # `@[local simp]` declarations act on the rest of their file: each becomes a plain theorem in
    # one module per old file, and every moved declaration of that file gets an
    # `attribute [local simp]` line for it (Transformer.context_for)
    for n, p in place.items():
        if p.kind != "helper" or n not in decls:
            continue
        d = decls[n]
        head = decl_text(sources[d.module], d)[:200]
        if re.match(r"\s*@\[local simp\]", head):
            p.module = "OSR.Toolkit.LocalSimp." + d.module.split(".")[-1]
            p.kind = "helper"
            LOCAL_SIMP.setdefault(d.module, []).append(n)
    break_cycles(place, decls)
    return place, moving


LOCAL_SIMP: dict[str, list[str]] = {}


def module_edges(place, decls):
    """Module → module → one witness (declaration, used declaration)."""
    edges = collections.defaultdict(dict)
    for n, p in place.items():
        if p.kind == "drop" or n not in decls:
            continue
        for u in decls[n].uses:
            q = place.get(u)
            if q is None or q.kind == "drop" or q.module == p.module:
                continue
            edges[p.module].setdefault(q.module, []).append((n, u))
    return edges


def fixed_place(module: str) -> bool:
    return module.endswith(".Stated") or module.startswith("OSR.Toolkit.Statements.")


def break_cycles(place, decls, rounds: int = 200):
    """Move helpers until the modules form no import cycle: along a cycle edge X → Y made by
    `n` (in X) using `u` (in Y), a movable `u` moves down into X, else a movable `n` moves up
    into Y.  Statements and catalogue theorems never move."""
    movable = lambda n: place[n].kind in ("helper",)
    for _ in range(rounds):
        edges = module_edges(place, decls)
        g = {m: set(t) for m, t in edges.items()}
        cyc = cycles(g)
        if not cyc:
            return
        moved = 0
        for comp in cyc:
            cs = set(comp)
            done = False
            for x in sorted(cs):
                for y, wit in sorted(edges.get(x, {}).items()):
                    if y not in cs:
                        continue
                    # is there a path back from y to x? (inside the component: yes)
                    for n, u in wit:
                        if movable(u) and not fixed_place(place[u].module) and not fixed_place(x):
                            place[u].module = x
                            moved += 1
                            done = True
                        elif movable(n) and not fixed_place(y) and not fixed_place(place[n].module):
                            place[n].module = y
                            moved += 1
                            done = True
                    if done:
                        break
                if done:
                    break
        if not moved:
            return


def namespace_of(module: str) -> str:
    sec = section_of(module)
    if sec:
        return f"OSR.Rubi.{sec}"
    if module.startswith("OSR.Toolkit.Statements."):
        return "OSR.Toolkit.Statements"
    return "OSR.Toolkit"


def name_helpers(place, decls, sources):
    """New names of helpers: the new namespace plus the name as declared (`Helpers.repo`)."""
    for n, p in place.items():
        if p.kind != "helper":
            continue
        d = decls[n]
        src = sources[d.module]
        declared = src.slice(d.selection)
        if declared.startswith("_root_.") or re.match(r"[A-Z]", declared) and "." in declared \
                and declared.split(".")[0] != "Helpers":
            # `PowerLaws.defined_add` extends a type's namespace (dot notation): kept as is
            p.name = declared.removeprefix("_root_.") if declared.startswith("_root_.") else \
                (n.split(".0.", 1)[1] if private_old(n) else n)
            p.kind = "helper-fixed"
            continue
        p.name = namespace_of(p.module) + "." + declared
    taken = collections.Counter(p.name for p in place.values() if p.kind not in ("drop",))
    for n, p in place.items():
        if p.kind == "helper" and taken[p.name] > 1:
            ns, sname = p.name.rsplit(".", 1)
            tag = decls[n].module.split(".")[-1]
            p.name = f"{ns}.{tag[:1].lower()}{tag[1:]}_{sname}"
    return place


TYPE_NAMESPACES = {"Expr", "CRule", "Cond", "Interp", "Rule", "Shape", "Calc", "OMObject",
                   "Real", "Complex", "List", "Nat", "Int", "Rat", "Option", "Fin", "Finset",
                   "Set", "Polynomial", "Ext", "HeadSem", "Meaning", "Subst", "PowerExt"}


def topo_users_first(names, decls):
    names = set(names)
    seen, out = set(), []

    def visit(n):
        stack = [(n, iter(sorted(decls[n].used_by)))]
        seen.add(n)
        while stack:
            cur, it = stack[-1]
            for u in it:
                if u in names and u not in seen:
                    seen.add(u)
                    stack.append((u, iter(sorted(decls[u].used_by))))
                    break
            else:
                stack.pop()
                out.append(cur)

    for n in sorted(names):
        if n not in seen:
            visit(n)
    return list(reversed(out))
