#!/usr/bin/env python3
"""Split big files of statements or proofs into smaller ones, without changing a statement or a proof.

    python3 scripts/split_proofs.py plan FILE...          show the parts; change nothing
    python3 scripts/split_proofs.py split FILE...         write the parts, and remove the file
    python3 scripts/split_proofs.py by-plan PLAN...       split shared files into the parts that a plan names
    python3 scripts/split_proofs.py imports [FILE...]     shorten the imports of the files, or of all changed ones
    python3 scripts/split_proofs.py check [BASE]          compare the texts with BASE (sharom/main)
    python3 scripts/split_proofs.py check --compiled DIR  and the compiled statements with a copy of the old
                                                          .lake/build/lib/lean in DIR

A big file is slow to build, for one file can't use many cores, and an edit in it makes all below it run again.

**What stays together.**  All declarations of a rule (one section and number): its variants, their proofs, and the
helpers that only they use.  A helper that several parts use goes into a new file of the folder `Lemmas` of the section.
`--shared "Name|What it is about."` names that file; without it, `plan` lists the helpers, and `split` stops.  With
`--shared "Name|What it is about.|helper,helper"`, given several times, they go into several files.  If a rule uses the
theorem of another rule, its part imports the other one's.  A rule with more than 850 lines has its proofs over the reals
in a part of its own.

**Where it cuts.**  The rules are taken in the order of their numbers, and cut into parts of at most about LINES lines
(`--lines`, 500), rather between two kinds of integrands than within one, or fewer where Lean needed long: Lake's logs in `.lake/build` say which steps took over half a second.
`--name OLD=NEW` gives a part a better name than the one that `plan` shows.
Rules that have no proof yet, but whose row names the file, go to the part with their neighbors.

**What a part repeats.**  The namespace, and each section that holds one of its declarations, with the `open`s,
variables, options, local attributes, and macros above that declaration.  A `macro_rules` counts from its place
to the end of the file, unless it is for a `local syntax` of its section, so all parts with something below it repeat it.  Macros that a part does not use are
left out, and so are the names in a local attribute that the part does not have.

**Shared files.**  A file of lemmas has no rules to cut between: what counts is which files use which part, for all of
them are checked again when a statement in it changes.  A plan lists the parts, with paths from the folder of the library (OSR/):

    = OSR/Toolkit/General.lean
    Toolkit/EqualValues | Expressions with equal values wherever they are defined.
     EqualValuesWhereDefined rewriting_holds_of_equal_values

`by-plan` writes the parts and removes the file.  The imports of other files are up to you.

**What goes.**  The last branch of a `first | ... | (trace_state; sorry)`, a rest of the work on a proof.  No proof
takes it, or it would depend on `sorryAx`.  `check` allows this one difference in the texts, and counts it.

**What follows.**  data/layout-v2.tsv, data/claims.tsv, data/names/files.tsv, and the imports of other files.  Then:

    python3 scripts/aggregate.py
    python3 scripts/split_proofs.py imports       builds with Loial; each part begins with all imports of the old file
    loial build --importers PARTS
    python3 scripts/split_proofs.py check
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

from proof_split.compare import (DUMP, compare, compare_compiled, in_context, misplaced,
                                 rules_and_theorems)
from proof_split.group_rules import (ACTIONS, FUNCTION, TITLE, base_names, cut, described, groups,
                                     kinds_of, loosely, ranges, seconds)
from proof_split.imports import OFTEN, loial, shorten_imports
from proof_split.plan import column_of, reach, rows_of, show, split_plan
from proof_split.render import (SORRY, Part, closes, items_joined, level, render, visible,
                                without_names, without_sorry)
from proof_split.source import (CLAIMS, COMMAND, DECL, EVERYWHERE, FILES, HERE, IDENT, IMPORT,
                                KINDS, LAYOUT, LIBRARY, LONG, ROOT, RULE, SCOPE, SECONDS, File,
                                Item, Stop, blank, key, read, rule_names, unused_macros, uses,
                                words_of)
from proof_split.write import names, repeat, split, split_by_plan, uses_cache


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0], epilog="See the text at the top of this script.")
    ap.add_argument("command", choices=("plan", "split", "by-plan", "imports", "check"))
    ap.add_argument("files", nargs="*", help="proofs files; for `check`, the commit to compare with")
    ap.add_argument("--lines", type=int, default=500, help="the most lines of a part, unless one rule has more")
    ap.add_argument("--shared", action="append", default=[], metavar='"NAME|TEXT[|HELPERS]"', help="a file for shared helpers")
    ap.add_argument("--name", action="append", default=[], metavar="OLD=NEW", help="another name for a part")
    ap.add_argument("--jobs", type=int, default=3, help="cores for Loial")
    ap.add_argument("--compiled", type=Path, metavar="DIR", help="compiled files from before, for `check`")
    a = ap.parse_args(argv)
    try:
        if a.command == "check":
            return 0 if compare(a.files[0] if a.files else "sharom/main", a.compiled) else 1
        if a.command == "imports":
            return 0 if shorten_imports(a.files, a.jobs) else 1
        if a.command == "by-plan":
            for name in a.files:
                for p in split_by_plan(Path(name).resolve()):
                    print(f"wrote {p.relative_to(ROOT)}: {p.read_text(encoding='utf-8').count(chr(10))} lines")
            return 0
        if a.shared and len(a.files) > 1:
            ap.error("--shared is for one file")
        for name in a.files:
            path = (ROOT / name).resolve()
            file, parts, facts, notes = split_plan(path, a.lines, a.shared, dict(x.split("=") for x in a.name))
            show(path, file, parts, facts, notes)
            if a.command == "split" and len(parts) > 1:
                if facts["left"]:
                    raise Stop("helpers that several parts use have no file yet")
                uses_cache[facts["module"]] = facts["use"]
                for p in split(path, file, parts, facts["module"]):
                    print(f"wrote {p.relative_to(ROOT)}")
    except Stop as e:
        print(f"split_proofs: {name if a.command in ('plan', 'split') else a.command}: {e}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
