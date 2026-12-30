#!/usr/bin/env python3
"""Check that the Lean rule data is the core-v2 translation of the Rubi files.

This checks statements; use Loial separately to check the theorems. The
extension claims the whole algebraic domain, not just the forms Mathematica
can bind after automatic simplification. A finite Sum of Int's is read as the
residual integral of that finite sum, as in scripts/rubi_reading/local_terms.py.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re

from rubi_restated import term
from rubi_shapes import rewrite
from rubi_state.lean_terms import ff, lean_cond, lean_expr, lean_str
from rubi_state.rule_translation import translate
from rubi_state.symbols import HEADS

ROOT = Path(__file__).resolve().parents[1]
MODULES = {
    '04_07': ROOT / 'OSR/RubiExtension/Chapter04/Section04_07/Statements.lean',
    '06_07': ROOT / 'OSR/RubiExtension/Chapter06/Section06_07/Statements.lean',
}


def sum_of_integrals(t):
    if (isinstance(t, list) and len(t) == 3 and t[0] == 'Sum'
            and isinstance(t[1], list) and len(t[1]) == 3 and t[1][0] == 'Int'):
        return ['Int', ['Sum', t[1][1], t[2]], t[1][2]]
    return t


def rules():
    for path in sorted((ROOT / 'rubi-extension').glob('*.m')):
        src = path.read_text()
        for rule_id, text in re.findall(r'\(\* (integration\.\w+) \*\)(.*?)(?=\(\* integration\.|\Z)',
                                        src, re.S):
            lhs, tail = text.split(':=')
            rhs, selector = tail.split('/;')
            pat = term(re.sub(r'\b(x)_Symbol\b', r'\1', lhs).strip())
            tests = ['List', *(term(s.strip()) for s in selector.split('&&'))]
            result = rewrite(term(rhs.strip()), sum_of_integrals)
            data = translate(ff(pat), ff(tests), ff(result), v2=True, pattern_domain=False)
            yield rule_id, path.relative_to(ROOT), data


def render(entries):
    if not entries or len({r[1][0] for r in entries}) != len(entries):
        raise ValueError('missing or duplicate Rubi extension IDs')
    imports = sorted({HEADS[h][1] for _, (_, _, d) in entries for h in d['heads']})
    lines = ['module', '', 'public import OSR.HeadSemantics',
             *(f'public import {m}' for m in imports), '', '@[expose] public section', '',
             '/-! # Two affine angles: Rubi-facing statements', '',
             'Generated from `rubi-extension/*.m` by `scripts/check_rubi_extension.py --write`. -/', '',
             'namespace OSR.RubiExtension', '', 'open OSR OSR.Calculus', '']
    for priority, (rule_id, path, d) in entries:
        name = rule_id.removeprefix('integration.')
        conditions = ',\n    '.join(lean_cond(c) for c in d['conditions'])
        ints = ',\n    '.join(f'({lean_str(k)}, {lean_expr(e)})' for k, e in d['integrals'])
        heads = ', '.join(HEADS[h][0] for h in d['heads'])
        lines += [f'def {name} : CalculusRule where', f'  id := {lean_str(rule_id)}',
                  f'  shape := .{d["shape"]}; x := {lean_str(d["x"])}',
                  f'  body := {lean_expr(d["body"])}', f'  result := {lean_expr(d["result"])}',
                  f'  integrals := [{ints}]',
                  f'  independent := [{", ".join(map(lean_str, d["independent"]))}]',
                  f'  conditions := [{conditions}]', f'  priority := {priority}',
                  f'  description := {lean_str(re.sub(r"^rubiExtension[0-9_]+", "", name))}',
                  f'  provenance := ⟨.authored, [⟨"OSR Rubi extension", {lean_str(str(path))}, none, none⟩]⟩', '',
                  f'noncomputable def {name}.heads : List HeadSemantics := [{heads}]', '']
    return '\n'.join([*lines, 'end OSR.RubiExtension', ''])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='write the translated Lean statements')
    args = parser.parse_args()
    entries = list(enumerate(rules(), 90000))
    ledger = (ROOT / 'data/rubi-extension.tsv').read_text().splitlines()[1:]
    written_ids = [e[1][0] for e in entries]
    if written_ids != [line.split('\t', 1)[0] for line in ledger]:
        parser.exit(1, 'rubi-extension/*.m and data/rubi-extension.tsv differ in IDs or order\n')
    for section, module in MODULES.items():
        expected = render([e for e in entries if e[1][0].startswith(f'integration.rubiExtension{section}')])
        if args.write:
            module.write_text(expected)
        elif module.read_text() != expected:
            parser.exit(1, f'{module.relative_to(ROOT)} differs from the Rubi translation\n')
        print(f'{module.relative_to(ROOT)} agrees with the Rubi translation')


if __name__ == '__main__':
    main()
