"""Shorten and recheck imports with Loial."""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path

from .source import ROOT, Stop

# --------------------------------------------------------------------------------------------------------- imports

def loial(files: list[Path], jobs: int, *options: str) -> tuple[bool, dict[str, str]]:
    """Whether Loial builds the files, and the errors of each module that Lean rejects."""
    out = subprocess.run(["nice", "-n", "5", "loial", "build", "--json", f"-j{jobs}", *options, *map(str, files)],
                         cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout.strip()
    if not out.startswith("{"):
        raise Stop(f"loial did not finish: {out[-500:]}")
    answer = json.loads(out)
    return answer["ok"], {u["module"]: "\n".join(m["data"] for m in u["messages"] if m["severity"] == "error") or str(u["reason"])
                          for u in answer["unfinished"] if u["status"] == "rejected"}


# imports that proofs often need though nothing in the compiled file says so
OFTEN = ("OSR.Toolkit.Syntax", "Mathlib.Tactic.Linter.Style")


def shorten_imports(names: list[str], jobs: int) -> bool:
    """The imports that `just fix-imports` would write, for many files at once, and checked by Loial instead of Lean."""
    import fix_imports as f   # it needs a built library
    files = {f.module_of(p): p for p in ([(ROOT / n).resolve() for n in names] or f.changed())}
    good, errors = loial([*files.values()], jobs)
    if not good:
        raise Stop("the files have to build first: " + "; ".join(f"{m}: {e[:300]}" for m, e in errors.items()))
    first = {m: list(f.g.parse(p.read_text(encoding="utf-8")).imports) for m, p in files.items()}
    settled: set[str] = set()

    def rescues(m: str, new: list) -> list[list]:
        return sorted((imports for _, imports in f.rescues(first[m], new)), key=lambda i: i[-1].module not in OFTEN)
    for _ in range(4):
        texts = {m: p.read_text(encoding="utf-8") for m, p in files.items()}
        headers = {m: f.g.parse(t) for m, t in texts.items()}
        facts = f.survey({m: f.built(m) for m in files}, texts)
        tries = {}
        for m, h in headers.items():
            new = f.plan(m, list(h.imports), facts).imports
            if m not in settled and new != list(h.imports):
                tries[m] = [new, *rescues(m, new)]
        if not tries:
            break
        todo, tried = set(tries), {}
        while todo:
            for m in todo:
                if not tries[m]:   # back to what compiled
                    files[m].write_text(texts[m], encoding="utf-8")
                    settled.add(m)
                    print(f"  {m}: no shorter list of imports compiles")
                else:
                    tried[m] = tries[m].pop(0)
                    files[m].write_text(f.g.render(headers[m], sorted(tried[m], key=f.g.order)), encoding="utf-8")
            good, errors = loial([*files.values()], jobs)
            if good:
                break
            todo = errors.keys() & (tries.keys() - settled)
            for m in todo:   # a tactic that is not needed can name a lemma: the proof doesn't say so, but Lean stops
                have = {i.module for i in tried.get(m, ())}
                graph = facts.graph
                inside = set(graph.members(graph.everything(graph.through([i for i in first[m] if i.module in graph.index]))))
                homes = [{h for h in f.homes(n).values() if h in inside} for n in set(f.UNKNOWN.findall(errors[m]))]
                more = sorted({min(h) for h in homes if h and not h & have})
                # Lean says so itself if an import has to be public
                shown = set(re.findall(r"consider adding `public import (\S+)`", errors[m])) - {i.module for i in tried[m] if i.public}
                if more or shown:
                    new = [*(i for i in tried[m] if i.module not in shown), *(f.g.Import(x, keep=f.KEEP) for x in more if x not in shown),
                           *(f.g.Import(x, public=True) for x in sorted(shown))]
                    tries[m] = [new, *rescues(m, new)]
            if not todo:
                raise Stop("; ".join(f"{m}: {e[:300]}" for m, e in errors.items()))
    for m, p in files.items():
        print(f"  {len(first[m])} imports before, {len(f.g.parse(p.read_text(encoding='utf-8')).imports)} now: {p.relative_to(ROOT)}")
    return not f.check([*files.values()])
