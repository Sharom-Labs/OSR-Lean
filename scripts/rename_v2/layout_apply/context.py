"""Top-level context and syntax carried with a moved declaration."""

from __future__ import annotations

import re

from .placement import LOCAL_SIMP
from .references import private_old
from .source import Src, context_at, scope_at


class DeclarationContext:
    def stray_commands(self, src: Src, covered) -> list[tuple[int, str]]:
        """Top-level commands outside declarations, other than scope and context commands."""
        out = []
        cov = sorted(covered)
        i = 0
        depth = 0
        for ln, l in enumerate(src.lines):
            off = src.starts[ln]
            opened = depth
            depth += l.count("/-") - l.count("-/")
            if opened > 0 or l.startswith("/-"):
                continue
            while i < len(cov) and cov[i][1] <= off:
                i += 1
            if i < len(cov) and cov[i][0] <= off < cov[i][1]:
                continue
            if not l or l[0] in " \t)]}|" or l.startswith(("--", "/-", "-/", "module", "public import",
                                                          "import", "namespace", "end", "section",
                                                          "noncomputable section", "@[expose]",
                                                          "public section", "open ", "variable",
                                                          "set_option", "local ", "macro_rules",
                                                          "universe", "attribute [local")):
                continue
            out.append((ln, l))
        return out

    # contexts ---------------------------------------------------------------------

    def dead_namespaces(self) -> set[str]:
        """Namespaces no declaration has afterwards (an `open` of one is dropped).  A
        declaration that keeps its name (`_root_.X.y`) keeps its namespace alive."""
        live = set()
        # moved declarations that keep their names are written in full where they are used,
        # so they do not keep a namespace alive
        finals = [p.name for p in self.place.values() if p.kind not in ("drop", "helper-fixed")]
        finals += [n for n, d in self.decls.items()
                   if d.module not in self.moving and not private_old(n)]
        for name in finals:
            parts = name.split(".")[:-1]
            for i in range(1, len(parts) + 1):
                live.add(".".join(parts[:i]))
        return {ns for ns in self.all_namespaces if ns not in live}

    def fix_open(self, line: str, dead: set[str], old_ns: str) -> str | None:
        m = re.match(r"^(\s*open\s+)(.*?)(\s+in)?\s*$", line, re.S)
        if not m:
            return line
        head, body, tail = m.group(1), m.group(2), m.group(3) or ""
        if "(" in body or "hiding" in body or "renaming" in body or "→" in body:
            ns = body.split()[0]
            full = self.resolve_ns(ns, old_ns)
            if full in dead:
                return None
            pm = re.fullmatch(r"(\S+)\s*\(([^()]*)\)", body.strip())
            if pm:
                # explicit names: the moved ones are written by their new names where used
                names = [x for x in pm.group(2).split() if f"{full}.{x}" not in self.place]
                if not names:
                    return None
                return f"{head}{pm.group(1)} ({' '.join(names)}){tail}"
            return line
        kept = [t for t in body.split() if self.resolve_ns(t, old_ns) not in dead]
        if not kept:
            return None
        return head + " ".join(kept) + tail

    def resolve_ns(self, ns: str, old_ns: str) -> str:
        ns = ns.removeprefix("_root_.")
        parts = old_ns.split(".") if old_ns else []
        for i in range(len(parts), -1, -1):
            cand = ".".join(parts[:i] + [ns]) if i else ns
            if cand in self.all_namespaces:
                return cand
        return ns

    def context_for(self, src: Src, line: int, dead: set[str], target: str = "") -> tuple:
        old_ns = scope_at(src, line)
        out = []
        local_names = self.short_names.get(src.module, {})
        blocks = list(context_at(src, line))
        simps = [self.place[n].name for n in LOCAL_SIMP.get(src.module, ())
                 if self.place[n].kind != "drop"]
        if simps and not target.startswith("OSR.Toolkit.LocalSimp."):
            self.context_needs |= set(simps)
            out.append("attribute [local simp] " + " ".join("_root_." + x for x in simps))
        for block in blocks:
            if block.lstrip().startswith("open"):
                fixed = self.fix_open(block, dead, old_ns)
                if fixed:
                    out.append(fixed)
                continue
            if block.lstrip().startswith("variable"):
                out.append(block)
                continue
            # local macros: rename the moved declarations they name, textually
            def sub(m):
                w = m.group(0)
                new = local_names.get(w)
                if new is None and "." in w:
                    parts = old_ns.split(".") if old_ns else []
                    for i in range(len(parts), -1, -1):
                        cand = ".".join(parts[:i] + [w]) if i else w
                        if cand in self.vis_to_new:
                            new = self.vis_to_new[cand]
                            break
                if new:
                    self.context_needs.add(new)
                    return "_root_." + new
                # a declaration that stays, reached through the old namespace: written in full,
                # since the macro is now defined in another namespace
                parts = old_ns.split(".") if old_ns else []
                for i in range(len(parts), 0, -1):
                    cand = ".".join(parts[:i] + [w])
                    if cand in self.staying_names:
                        return "_root_." + cand
                return w
            out.append(re.sub(r"(?<![\w.])[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*(?![\w])", sub, block))
        return tuple(out)

    # the run --------------------------------------------------------------------------
