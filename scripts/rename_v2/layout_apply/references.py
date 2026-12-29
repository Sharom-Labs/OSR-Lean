"""Chunks of Lean source and their resolved reference edits."""

from __future__ import annotations

import collections
import re
from dataclasses import dataclass, field

from .source import SYNTAX_DECL, Src, decl_extent, fill_range, rel, resolved_by_nesting

# ---------------------------------------------------------------- the transformation

@dataclass
class Chunk:
    name: str               # old full name of the top-level declaration
    module: str             # old module
    start: int
    end: int
    text: str = ""
    context: tuple = ()
    target: str = ""        # new module
    order: tuple = ()
    needs: set = field(default_factory=set)  # modules its context names
    need_names: dict = field(default_factory=dict)


def private_old(n: str) -> bool:
    return n.startswith("_private.")


def edit(text: str, edits: list[tuple[int, int, str]], base: int) -> str:
    """Apply non-overlapping (start, end, replacement) edits given in file offsets."""
    out, pos = [], base
    for s, e, r in sorted(edits):
        if s < pos:
            continue
        out.append(text[pos - base:s - base])
        out.append(r)
        pos = e
    out.append(text[pos - base:])
    return "".join(out)


class ReferenceEdits:
    def new_name(self, n: str) -> str | None:
        p = self.place.get(n)
        if p is None or p.kind == "drop":
            return None
        return p.name

    def new_module(self, n: str) -> str | None:
        p = self.place.get(n)
        if p is None:
            return None if self.decls[n].module in self.moving else self.decls[n].module
        return None if p.kind == "drop" else p.module

    # reference edits -------------------------------------------------------------

    def usage_index(self, src: Src):
        cache = self.__dict__.setdefault("_uidx", {})
        if src.module not in cache:
            us = sorted(self.usages.get(src.module, ()), key=lambda u: (u.span[0], u.span[1]))
            cache[src.module] = (us, [src.off(u.span[0], u.span[1]) for u in us])
        return cache[src.module]

    def ref_edits(self, src: Src, lo: int, hi: int, old_ns_of, new_ns: str | None):
        """Edits renaming the references in [lo, hi) of a source file.  `new_ns` is the
        namespace the text is written in afterwards (None: unchanged)."""
        edits = []
        us, offs = self.usage_index(src)
        import bisect
        for k in range(bisect.bisect_left(offs, lo), bisect.bisect_left(offs, hi)):
            u = us[k]
            s = offs[k]
            e = src.off(u.span[2], u.span[3])
            text = src.text[s:e]
            if not re.fullmatch(r"[\w.'!?₀-₉ℝℂ_]+", text):
                continue
            if s > 0 and src.text[s - 1] == "." or "." in text and not self.decls.get(u.target) \
                    and False:
                # generalized field notation (`L.defined_add`): resolved through the type
                continue
            target = u.target
            old_ns = old_ns_of(u.span[0])
            ns = old_ns if new_ns is None else new_ns
            visible = target.split(".0.", 1)[1] if private_old(target) else target
            new = self.new_name(target)
            if target in self.fields and "." not in text:
                # a structure field written by its own name (`{ pow_ne := … }`, `with`)
                continue
            if new is not None and new != target:
                edits.append((s, e, rel(new, ns)))
            elif new is not None and self.place[target].kind == "helper-fixed" and text != new:
                edits.append((s, e, "_root_." + new))
            elif new is None and target in self.place:
                self.report["reference to a dropped declaration"] += 1
            elif new_ns is not None and target not in self.place and \
                    self.captured(text, new_ns, visible):
                # a declaration that stays, written short, would now resolve to a moved one
                edits.append((s, e, "_root_." + visible))
            elif new_ns is not None and resolved_by_nesting(text, visible, old_ns) \
                    and text != visible:
                edits.append((s, e, rel(visible, ns)))
        return edits + self.unrecorded(src, lo, hi, edits)

    def unrecorded(self, src: Src, lo: int, hi: int, edits) -> list:
        """Occurrences the .ilean files do not record (the alternatives of `first` that were
        not taken, for example) of a name renamed elsewhere in the same range: renamed alike."""
        seen: dict[str, set[str]] = collections.defaultdict(set)
        spans = set()
        for s, e, new in edits:
            old = src.text[s:e]
            if "." not in old:
                seen[old].add(new)
            spans.add(s)
        rep = {k: next(iter(v)) for k, v in seen.items() if len(v) == 1 and len(k) > 1}
        if not rep:
            return []
        out = []
        text = src.text
        pat = re.compile(r"(?<![\w.'])(" + "|".join(map(re.escape, sorted(rep, key=len, reverse=True)))
                         + r")(?![\w'])")
        for m in pat.finditer(text, lo, min(hi, len(text))):
            if m.start() in spans or re.match(r"\s*:=", text[m.end():m.end() + 40]):
                # a field or binder of the same name, not the declaration
                continue
            if m.group(1) in self.field_short:
                continue
            out.append((m.start(), m.end(), rep[m.group(1)]))
            self.report["unrecorded occurrences renamed"] += 1
        return out

    def captured(self, text: str, ns: str, visible: str) -> bool:
        """Whether `text`, written in namespace `ns`, names a moved declaration (other than
        `visible`) through `ns` or one of its parents."""
        if not hasattr(self, "_new_names"):
            self._new_names = {p.name for p in self.place.values() if p.kind != "drop"}
        parts = ns.split(".")
        for k in range(len(parts), 0, -1):
            cand = ".".join(parts[:k]) + "." + text
            if cand != visible and cand in self._new_names:
                return True
        return False

    # chunks ---------------------------------------------------------------------

    def chunks_of(self, module: str) -> tuple[list[Chunk], list[str], list[str]]:
        """Top-level declarations of a moving module, its global syntax commands, and the
        top-level commands that are neither (reported)."""
        src = self.sources[module]
        for d in self.by_module.get(module, ()):
            if d.range is None:
                fill_range(src, d)
        ds = sorted(self.by_module.get(module, ()),
                    key=lambda d: (d.range[0], d.range[1], -d.range[2]))
        chunks: list[Chunk] = []
        syntax: list[str] = []
        local_kw = set(re.findall(r'^\s*local\s+(?:syntax|macro)\s+(?:\(name\s*:=\s*\w+\)\s*)?"([^"]+)"',
                                  src.text, re.M))

        def is_local_rules(block: str) -> bool:
            kws = re.findall(r"\(\w+\|\s*([^\s$\[(]+)", block)
            return bool(kws) and any(k in local_kw for k in kws)
        covered: list[tuple[int, int]] = []
        for d in ds:
            start, end = decl_extent(src, d)
            if chunks and start < chunks[-1].end and end <= chunks[-1].end + 1:
                # nested (a `where` helper, a structure field): follows its parent
                parent = chunks[-1].name
                p, pp = self.place.get(d.name), self.place.get(parent)
                if p and pp and p.kind != "drop" and pp.kind != "drop":
                    p.module = pp.module
                    if p.kind in ("helper", "helper-fixed"):
                        rest = d.name[len(parent):] if d.name.startswith(parent) else ""
                        if rest.startswith("."):
                            p.name = pp.name + rest
                continue
            if covered and start < covered[-1][1]:
                continue
            body = src.text[start:end]
            covered.append((start, end))
            first = body.lstrip().split("\n", 1)[0]
            if SYNTAX_DECL.match(first) or d.name.split(".")[-1].startswith("_aux_"):
                m = SYNTAX_DECL.match(first)
                if m and not m.group(1) and not is_local_rules(body):
                    syntax.append((start, body))
                continue
            chunks.append(Chunk(d.name, module, start, end))
        # global syntax the .ilean records no declaration for (`macro "name" : tactic => …`)
        ln = 0
        while ln < len(src.lines):
            l = src.lines[ln]
            off = src.starts[ln]
            m = SYNTAX_DECL.match(l)
            if m and not l[:1].isspace() and not m.group(1) and \
                    not any(a <= off < b for a, b in covered):
                j = ln + 1
                while j < len(src.lines) and src.lines[j][:1] in (" ", "\t", "|") and \
                        src.lines[j].strip():
                    j += 1
                block = "\n".join(src.lines[ln:j])
                if all(block != b for _, b in syntax) and not is_local_rules(block):
                    syntax.append((off, block))
                covered.append((off, src.starts[j]))
                ln = j
                continue
            ln += 1
        covered.sort()
        return chunks, syntax, covered
