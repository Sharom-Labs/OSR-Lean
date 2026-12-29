"""Transform the old Lean declarations and their users."""

from __future__ import annotations

import collections
import re
from pathlib import Path

import graph

from .context import DeclarationContext
from .placement import LOCAL_SIMP, load_renames, name_helpers, namespace_of, plan
from .references import Chunk, ReferenceEdits, edit, private_old
from .render import ModuleOutput
from .source import ROOT, Src, module_path, rel, scope_at


class Transformer(ReferenceEdits, DeclarationContext, ModuleOutput):
    def __init__(self, ilean: Path):
        self.decls, usages = graph.load(ilean)
        self.renames = load_renames()
        self.usages = collections.defaultdict(list)
        for u in usages:
            self.usages[u.module].append(u)
        self.sources: dict[str, Src] = {}
        mods = {d.module for d in self.decls.values()}
        for top in ("OSR", "OSRTest"):
            for f in (ROOT / top).rglob("*.lean"):
                mods.add(".".join(f.relative_to(ROOT).with_suffix("").parts))
        for m in mods:
            if module_path(m).exists():
                self.sources[m] = Src(m)
        # carry .ilean positions over to the files as they are now
        for d in self.decls.values():
            src = self.sources.get(d.module)
            if src is None or src.line_map is None:
                continue
            if d.range is not None:
                d.range = (src.map_line(d.range[0]), d.range[1], src.map_line(d.range[2]), d.range[3])
            d.selection = (src.map_line(d.selection[0]), d.selection[1],
                           src.map_line(d.selection[2]), d.selection[3])
        for m, us in self.usages.items():
            src = self.sources.get(m)
            if src is None or src.line_map is None:
                continue
            for u in us:
                u.span = (src.map_line(u.span[0]), u.span[1], src.map_line(u.span[2]), u.span[3])
        self.place, self.moving = plan(self.decls, self.renames, self.sources)
        self.place = name_helpers(self.place, self.decls, self.sources)
        self.report = collections.Counter()
        self.notes: list[str] = []

    # names -----------------------------------------------------------------


    def prepare(self):
        self.context_needs = set()
        self.staying_names = {n for n, d in self.decls.items()
                              if d.module not in self.moving and n not in self.place
                              and not private_old(n)}
        # structures and their fields, read from the sources (`structure S … where` and the
        # indented `field : …` lines after it)
        struct_fields: dict[str, set[str]] = collections.defaultdict(set)
        for src in self.sources.values():
            cur = None
            for line in src.lines:
                m = re.match(r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|public\s+)*"
                             r"(?:structure|class)\s+([\w']+)", line)
                if m:
                    cur = m.group(1)
                    continue
                if cur and line and not line[0].isspace() and not line.startswith("--"):
                    cur = None
                if cur:
                    for f in re.findall(r"^\s+([\w']+)\s*:(?!=)", line):
                        struct_fields[cur].add(f)
        structs = {n for n in self.decls if n.rsplit(".", 1)[-1] in struct_fields}
        self.fields = {n for n in self.decls if n.rsplit(".", 1)[0] in structs
                       and n.rsplit(".", 1)[1] in struct_fields[n.rsplit(".", 2)[-2]]}
        self.field_short = {n.rsplit(".", 1)[1] for n in self.fields}
        self.by_module = collections.defaultdict(list)
        for d in self.decls.values():
            self.by_module[d.module].append(d)
        self.all_namespaces = set()
        for n in self.decls:
            vis = n.split(".0.", 1)[1] if private_old(n) else n
            parts = vis.split(".")[:-1]
            for i in range(1, len(parts) + 1):
                self.all_namespaces.add(".".join(parts[:i]))
        self.vis_to_new = {}
        self.new_to_module = {}
        for n, p in self.place.items():
            if p.kind != "drop" and n in self.decls:
                vis = n.split(".0.", 1)[1] if private_old(n) else n
                self.vis_to_new[vis] = p.name
                self.new_to_module[p.name] = p.module
        self.short_names = collections.defaultdict(dict)
        for n, p in self.place.items():
            if p.kind == "drop" or n not in self.decls:
                continue
            vis = n.split(".0.", 1)[1] if private_old(n) else n
            self.short_names[self.decls[n].module][vis.rsplit(".", 1)[-1]] = p.name

    def run(self):
        self.prepare()
        dead = self.dead_namespaces()
        new_modules: dict[str, list[Chunk]] = collections.defaultdict(list)
        syntax_modules: dict[str, str] = {}
        self.syntax_of: dict[str, str] = {}
        for module in sorted(self.moving):
            if module not in self.sources:
                self.notes.append(f"no source for {module}")
                continue
            src = self.sources[module]
            chunks, syntax, covered = self.chunks_of(module)
            if syntax:
                sm = "OSR.Toolkit.Syntax." + module.split(".")[-1]
                self.syntax_of[module] = sm
                syntax.sort()
                line_last = src.text.count("\n", 0, syntax[-1][0])
                opens = [c for c in self.context_for(src, line_last, dead)
                         if c.lstrip().startswith("open")]
                # the syntax keeps its old namespace: its kind names (`…tacticSampleDomain`)
                # must not clash with another module's copy
                syntax_ns = scope_at(src, line_last) or "OSR.Toolkit"
                syntax_modules[sm] = (module, syntax_ns, "\n".join(opens) + "\n\n" +
                                      "\n\n".join(b for _, b in syntax))
            for ln, l in self.stray_commands(src, covered):
                self.report["stray top-level command dropped"] += 1
                self.notes.append(f"{module}:{ln + 1}: {l[:100]}")
            for c in chunks:
                p = self.place.get(c.name)
                if p is None or p.kind == "drop":
                    self.report["declarations dropped (catalogue lists)"] += 1
                    continue
                d = self.decls[c.name]
                c.target = p.module
                new_ns = namespace_of(p.module)
                line0 = src.text.count("\n", 0, c.start)
                old_ns = scope_at(src, line0)
                ns_cache = {}

                def old_ns_of(line, _src=src, _cache=ns_cache):
                    if line not in _cache:
                        _cache[line] = scope_at(_src, line)
                    return _cache[line]

                edits = self.ref_edits(src, c.start, c.end, lambda _l: old_ns, new_ns)
                # the declaration's own name
                s = src.off(d.selection[0], d.selection[1])
                e = src.off(d.selection[2], d.selection[3])
                if p.kind == "helper-fixed":
                    own = "_root_." + p.name
                else:
                    own = rel(p.name, new_ns) if p.name.startswith(new_ns + ".") \
                        else "_root_." + p.name
                edits = [x for x in edits if not (x[0] >= s and x[1] <= e)]
                edits.append((s, e, own))
                text = edit(src.text[c.start:c.end], edits, c.start)
                text = re.sub(r"(^|\n)((?:@\[[^\]\n]*\]\s*)?)private\s+", r"\1\2", text, count=1)
                text = re.sub(r"^((?:[^\n]*\n)*?\s*(?:@\[[^\]\n]*\]\s*)?)private\s+(def|theorem|lemma|"
                              r"abbrev|noncomputable|instance|structure|inductive)", r"\1\2", text, count=1)
                if c.name in LOCAL_SIMP.get(module, ()):
                    text = re.sub(r"@\[local simp\]\s*", "", text, count=1)
                c.text = text
                self.context_needs = set()
                c.context = self.context_for(src, line0, dead, p.module)
                c.need_names = {x: self.new_to_module[x] for x in self.context_needs
                                if x in self.new_to_module}
                c.needs = set(c.need_names.values()) - {p.module}
                c.order = (module, c.start)
                new_modules[p.module].append(c)
        self.new_modules = new_modules
        self.syntax_modules = syntax_modules
        self.prune_context_needs()
        return new_modules
