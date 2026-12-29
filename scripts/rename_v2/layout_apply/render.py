"""Compute imports and write the new Lean modules."""

from __future__ import annotations

import collections
import re

from .placement import fixed_place, namespace_of, section_of
from .references import Chunk, edit, private_old
from .source import MATHLIB_MODULE, scope_at


class ModuleOutput:
    def prune_context_needs(self):
        """A name an `attribute [local …]` line of a moved section names may live in a module
        that imports the section's new module; that name is dropped from the line (reported)."""
        g = collections.defaultdict(set)
        for n, p in self.place.items():
            if p.kind == "drop" or n not in self.decls:
                continue
            for u in self.decls[n].uses:
                q = self.place.get(u)
                if q and q.kind != "drop" and q.module != p.module:
                    g[p.module].add(q.module)

        def reaches(a, b):
            seen, work = {a}, [a]
            while work:
                x = work.pop()
                if x == b:
                    return True
                for y in g.get(x, ()):
                    if y not in seen:
                        seen.add(y)
                        work.append(y)
            return False

        for mod, chunks in self.new_modules.items():
            for c in chunks:
                bad = [x for x, m in c.need_names.items() if m != mod and reaches(m, mod)]
                for x, m in c.need_names.items():
                    if x not in bad and m != mod:
                        g[mod].add(m)
                if not bad:
                    continue
                ctx = []
                for block in c.context:
                    if block.lstrip().startswith("attribute"):
                        for x in bad:
                            block = re.sub(r"\s*_root_\." + re.escape(x) + r"(?![\w.'])", "", block)
                        if not re.search(r"\]\s*\S", block):
                            continue
                    ctx.append(block)
                c.context = tuple(ctx)
                c.needs = {m for x, m in c.need_names.items() if x not in bad and m != mod}
                self.report["attribute names dropped (would make an import cycle)"] += len(bad)

    # modules ---------------------------------------------------------------------

    def old_imports(self, module: str) -> list[str]:
        src = self.sources[module]
        return re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", src.text, re.M)

    def safe_core(self) -> set[str]:
        """Modules that stay and import nothing that moves (transitively)."""
        if hasattr(self, "_safe"):
            return self._safe
        bad = set(self.moving)
        imports = {m: self.old_imports(m) for m in self.sources}
        changed = True
        while changed:
            changed = False
            for m, ims in imports.items():
                if m not in bad and any(i in bad for i in ims):
                    bad.add(m)
                    changed = True
        self._safe = {m for m in self.sources if m not in bad}
        self._unsafe_staying = {m for m in bad if m not in self.moving}
        return self._safe

    def imports_for(self, module: str, chunks: list[Chunk]) -> list[str]:
        safe = self.safe_core()
        out = set()
        for n in self.members.get(module, ()):
            for u in self.decls[n].uses:
                m = self.new_module(u)
                if m and m != module:
                    out.add(m)
        for old in {c.module for c in chunks}:
            out |= self.frontier(old)
        for c in chunks:
            out |= c.needs
        if not fixed_place(module):
            out.add(MATHLIB_MODULE)
        out.discard(module)
        return sorted(out)

    def frontier(self, module: str) -> set[str]:
        """What a module's code could see that stays importable: its imports that stay (not
        importing anything that moves), through the ones that move, and the global syntax
        modules made from every moving module it saw."""
        cache = self.__dict__.setdefault("_frontier", {})
        if module in cache:
            return cache[module]
        cache[module] = set()
        safe = self.safe_core()
        out = set()
        if module in self.syntax_of:
            out.add(self.syntax_of[module])
        for i in self.old_imports(module):
            if not i.startswith("OSR") or i in safe:
                out.add(i)
            elif i in self.sources:
                out |= self.frontier(i)
        cache[module] = out
        return out

    def order_chunks(self, module: str, chunks: list[Chunk]) -> list[Chunk]:
        by = {c.name: c for c in chunks}
        deps = {c.name: {u for u in self.decls[c.name].uses if u in by and u != c.name}
                for c in chunks}
        # nested declarations count for their parents
        nested_parent = {}
        for n, p in self.place.items():
            if p.module == module and n not in by:
                for c in chunks:
                    if n.startswith(c.name + ".") or (private_old(n) and False):
                        nested_parent[n] = c.name
        for c in chunks:
            extra = set()
            for u in self.decls[c.name].uses:
                if u in nested_parent and nested_parent[u] != c.name:
                    extra.add(nested_parent[u])
            deps[c.name] |= extra
        done, out = set(), []
        for c in sorted(chunks, key=lambda c: c.order):
            stack = [c.name]
            while stack:
                n = stack[-1]
                if n in done:
                    stack.pop()
                    continue
                pend = sorted((d for d in deps[n] if d not in done and d not in stack),
                              key=lambda d: by[d].order)
                if pend:
                    stack.append(pend[0])
                else:
                    done.add(n)
                    out.append(by[n])
                    stack.pop()
        return out

    def render(self, module: str, chunks: list[Chunk]) -> str:
        ns = namespace_of(module)
        kind = module.rsplit(".", 1)[-1]
        sec = section_of(module)
        title = {"Stated": "statements", "Lemmas": "lemmas"}.get(kind, "proofs")
        head = [f"module", ""]
        for i in self.imports_for(module, chunks):
            head.append(f"public import {i}")
        head += ["", "@[expose] public section", "noncomputable section", ""]
        if sec:
            head.append(f"/-! # Rubi section {sec[1:].replace('_', '.')}: {title} "
                        f"(core v2 layout, docs/core-v2.md) -/")
            head.append("")
        head.append(f"namespace {ns}")
        head.append("")
        body = []
        prev = None
        for c in self.order_chunks(module, chunks):
            key = (c.module, c.context)
            if key != prev:
                if prev is not None:
                    body.append("end\n")
                body.append("section")
                body.extend(c.context)
                body.append("")
                prev = key
            body.append(c.text.strip("\n") + "\n")
        if prev is not None:
            body.append("end\n")
        return "\n".join(head + body + [f"end {ns}", ""])

    def finish(self):
        self.members = collections.defaultdict(set)
        for n, p in self.place.items():
            if p.kind != "drop" and n in self.decls:
                self.members[p.module].add(n)

    def rewrite_staying(self) -> dict[str, str]:
        """New text of every staying module that refers to something that moved."""
        out = {}
        for m, src in self.sources.items():
            if m in self.moving:
                continue
            touched = [u for u in self.usages.get(m, ()) if u.target in self.place]
            ims = self.old_imports(m)
            if not touched and not any(i in self.moving for i in ims):
                continue
            gone = sorted({u.target for u in touched if self.place[u.target].kind == "drop"
                           and not u.target.split(".")[-1].startswith("_")})
            if gone and m.startswith("OSRTest."):
                # a test of the catalogue lists, which core v2 removes: removed with them
                self.notes.append(f"test removed {m}: uses {' '.join(gone[:5])}")
                self.report["tests removed (they test catalogue lists)"] += 1
                out[m] = None
                continue
            if gone:
                self.notes.append(f"staying {m} uses dropped {' '.join(gone[:5])}")
            cache = {}

            def ns_of(line, _src=src, _c=cache):
                if line not in _c:
                    _c[line] = scope_at(_src, line)
                return _c[line]

            edits = self.ref_edits(src, 0, len(src.text) + 1, ns_of, None)
            text = edit(src.text, edits, 0)
            # imports: an import of a moved module becomes the new modules it was used for
            needed = set()
            for d in self.by_module.get(m, ()):
                    for u in d.uses:
                        nm = self.new_module(u)
                        if nm and nm != m and u in self.place:
                            needed.add(nm)
            # what the module itself names (a test's `#check`, `#guard`, …), and what the
            # moved imports brought with them that stays
            for u in touched:
                nm = self.new_module(u.target)
                if nm and nm != m:
                    needed.add(nm)
            for i in ims:
                if i in self.moving:
                    needed |= {x for x in self.frontier(i) if x != m}
            dead = self.__dict__.setdefault("_dead", self.dead_namespaces())
            fixed_lines = []
            for k, l in enumerate(text.split("\n")):
                if re.match(r"^\s*open\s", l):
                    l2 = self.fix_open(l, dead, ns_of(k))
                    if l2 is None:
                        continue
                    l = l2
                fixed_lines.append(l)
            text = "\n".join(fixed_lines)
            lines = text.split("\n")
            new_lines, seen = [], set()
            inserted = False
            for l in lines:
                mm = re.match(r"^((?:public\s+)?(?:meta\s+)?import)\s+([\w.]+)\s*$", l)
                if mm and mm.group(2) in self.moving:
                    if not inserted:
                        for nm in sorted(needed):
                            if nm not in seen:
                                new_lines.append(f"{mm.group(1)} {nm}")
                                seen.add(nm)
                        inserted = True
                    continue
                if mm:
                    seen.add(mm.group(2))
                new_lines.append(l)
            if inserted and MATHLIB_MODULE not in seen:
                # the moved modules brought Mathlib with them
                idx = max((i for i, l in enumerate(new_lines)
                           if re.match(r"^(public\s+)?(meta\s+)?import|^module\s*$", l)), default=-1)
                new_lines.insert(idx + 1, f"public import {MATHLIB_MODULE}")
                seen.add(MATHLIB_MODULE)
            if not inserted and needed - seen:
                # insert after the last import
                idx = max(i for i, l in enumerate(new_lines) if re.match(r"^(public\s+)?import", l))
                for nm in sorted(needed - seen):
                    new_lines.insert(idx + 1, f"public import {nm}")
            out[m] = "\n".join(new_lines)
        return out

    def module_graph(self, rendered: dict[str, str]) -> dict[str, set[str]]:
        g = {}
        for m, text in rendered.items():
            g[m] = set(re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)", text, re.M))
        return g
