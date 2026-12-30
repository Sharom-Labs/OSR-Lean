#!/usr/bin/env python3
"""Check the one-to-one Rubi extension ledger and translated Lean statements.

This is a source check. Run Loial separately to check the Lean proofs.
"""
from __future__ import annotations

import argparse
import csv
from dataclasses import dataclass
from pathlib import Path
import re

from names.lean_source import Source, conclusion, signature, signature_end
from rubi_extension_angles import conclusion as angle_conclusion, lean_definitions, match_schema
import rubi_extension_harmonics as harmonics
import rubi_extension_reciprocal as reciprocal
from rubi_restated import term
from rubi_shapes import rewrite
from rubi_state.lean_terms import ff, lean_cond, lean_expr, lean_str
from rubi_state.rule_translation import translate
from rubi_state.symbols import HEADS

ROOT = Path(__file__).resolve().parents[1]
FIELDS = 'id rubi_file placement gap lean_real lean_complex measure tests upstream_status'.split()
KEY = r'integration\.rubiExtension\w+'
TYPED_RULES = {schema.ID: schema for schema in (harmonics, reciprocal)}
MODULES = {
    '04_07': 'OSR/RubiExtension/Chapter04/Section04_07/Statements.lean',
    '06_07': 'OSR/RubiExtension/Chapter06/Section06_07/Statements.lean',
}


@dataclass
class WrittenRule:
    id: str
    path: Path
    pattern: list
    result: list
    guards: list

    @property
    def name(self):
        return self.id.removeprefix('integration.')


def pattern(s):
    # Preserve optional blanks and require the actual symbol binder before
    # adapting that binder to the shared translator's untyped syntax.
    s, n = re.subn(r',\s*x_Symbol\s*\]\s*$', ',x]', s)
    if n != 1:
        raise ValueError('pattern must end in , x_Symbol]')
    pat = term(s.strip())
    if not isinstance(pat, list) or len(pat) != 3 or pat[0] != 'Int' or pat[2] != 'x':
        raise ValueError('expected an Int pattern')

    def reject_literal(t):
        if t == 'x':
            raise ValueError('use x_ (not a literal x) in the Int pattern')
        if isinstance(t, list):
            for u in t:
                reject_literal(u)

    reject_literal(pat[1])
    return pat


def clauses(guard):
    return ['List', *(guard[1:] if guard[0] == 'And' else [guard])]


def read_rules(root=ROOT):
    for file in sorted((root / 'rubi-extension').rglob('*.m')):
        src = file.read_text()
        parts = re.split(rf'\(\*\s*({KEY})\s*\*\)', src)
        header = re.match(r'\s*\(\*(.*?)\*\)', parts[0], re.S)
        if not header or not re.search(r'\bextends?\b.*?\.m\b', header[1], re.I | re.S) or not re.search(
                r'\bnot part of released Rubi\b|\bnone\b.*\bpart of released Rubi\b', header[1], re.S | re.I):
            raise ValueError(f'{file}: header must name the release files extended and say the rules are unreleased')
        if re.sub(r'\(\*.*?\*\)', '', parts[0], flags=re.S).strip() or len(parts) == 1:
            raise ValueError(f'{file}: missing rule ID')
        for key, block in zip(parts[1::2], parts[2::2], strict=True):
            try:
                lhs, tail = re.sub(r'\(\*.*?\*\)', '', block, flags=re.S).split(':=')
                rhs, guards = tail.split('/;')
                # The release table uses short aliases for inverse functions.
                rhs = re.sub(r'\bArc(Sinh?|Cosh?|Tanh?|Coth?|Sech?|Csch?)\[',
                             lambda m: 'A' + m[1].lower() + '[', rhs.strip())
                yield WrittenRule(key, file.relative_to(root), pattern(lhs), term(rhs), term(guards.strip()))
            except ValueError as err:
                raise ValueError(f'{file}: {key}: {err}') from err


def sum_of_integrals(t):
    # Numeric Table evaluates each residual with its actual integer index.
    if isinstance(t, list) and len(t) == 2 and t[0] == 'Total':
        table = t[1]
        if (isinstance(table, list) and len(table) == 3 and table[0] == 'Table'
                and isinstance(table[1], list) and len(table[1]) == 3 and table[1][0] == 'Int'):
            def zero_power(e):
                # Wolfram's 0^0 is Indeterminate; Lean's integer zeroth
                # power is 1. Translate the explicit zero-order branch.
                if (isinstance(e, list) and len(e) == 4 and e[0] == 'If'
                        and e[2] == 1 and isinstance(e[3], list) and e[3][0] == 'Power'
                        and e[1] == ['EqQ', e[3][2], 0]):
                    return e[3]
                return e

            return ['Int', ['Sum', rewrite(table[1][1], zero_power), table[2]], table[1][2]]
    return t


def translate_rule(rule, *, pattern_domain):
    result = rewrite(rule.result, sum_of_integrals)
    data = translate(ff(rule.pattern), ff(clauses(rule.guards)), ff(result),
                     v2=True, pattern_domain=pattern_domain)
    if data['undecided'] or data['unbound']:
        raise ValueError(f"{rule.id}: untranslated selectors or variables: {data['undecided']}, {data['unbound']}")
    return data


def bracket(xs):
    return '[' + ', '.join(xs) + ']'


def translated_fields(d):
    return {'shape': '.' + d['shape'], 'x': lean_str(d['x']),
            'body': lean_expr(d['body']), 'result': lean_expr(d['result']),
            'integrals': bracket(f'({lean_str(k)}, {lean_expr(v)})' for k, v in d['integrals']),
            'substs': bracket(f'({lean_str(k)}, {lean_expr(v)})' for k, v in d['substs']),
            'independent': bracket(map(lean_str, d['independent'])),
            'conditions': bracket(map(lean_cond, d['conditions']))}


def compact(s):
    # Normalize insignificant whitespace, but not contents of string literals.
    return tuple(re.findall(r'"(?:\\.|[^"\\])*"|[^\W\d][\w.]*|[^\s]', s))


def render(entries):
    imports = sorted({HEADS[h][1] for _, _, d in entries for h in d['heads']})
    lines = ['module', '', *(f'public import {m}' for m in (imports or ['OSR.HeadSemantics'])),
             '', '@[expose] public section', '', '/-! # Two affine angles: Rubi-facing statements', '',
             'Generated from `rubi-extension/*.m` by `scripts/check_rubi_extension.py --write`. -/', '',
             'namespace OSR.RubiExtension', '', 'open OSR OSR.Calculus', '']
    for priority, r, d in entries:
        fields = translated_fields(d)
        conditions = ',\n    '.join(lean_cond(c) for c in d['conditions'])
        ints = ',\n    '.join(f'({lean_str(k)}, {lean_expr(e)})' for k, e in d['integrals'])
        heads = ', '.join(HEADS[h][0] for h in d['heads'])
        lines += [f'def {r.name} : CalculusRule where', f'  id := {lean_str(r.id)}',
                  f'  shape := {fields["shape"]}; x := {fields["x"]}',
                  f'  body := {fields["body"]}', f'  result := {fields["result"]}', f'  integrals := [{ints}]',
                  f'  independent := {fields["independent"]}', f'  conditions := [{conditions}]',
                  f'  priority := {priority}',
                  f'  description := {lean_str(re.sub(r"^rubiExtension[0-9_]+", "", r.name))}',
                  f'  provenance := ⟨.authored, [⟨"OSR Rubi extension", {lean_str(r.path.as_posix())}, none, none⟩]⟩',
                  '', f'noncomputable def {r.name}.heads : List HeadSemantics := [{heads}]', '']
    return '\n'.join([*lines, 'end OSR.RubiExtension', ''])


def declarations(root):
    index = {}
    for path in sorted((root / 'OSR/RubiExtension').rglob('*.lean')):
        source = Source(path.read_text())
        for decl in source.declarations:
            if not decl.private:
                if decl.name in index:
                    raise ValueError(f'duplicate Lean declaration: {decl.name}')
                index[decl.name] = source, decl
    return index


def without_lean_comments(s):
    return re.sub(r'/\-.*?\-/|--[^\n]*', '', s, flags=re.S)


def fields_of(source, decl):
    """Read explicit CalculusRule fields, including a field after `;`."""
    pos = signature_end(source, decl)
    if compact(signature(source, decl)) != compact(': CalculusRule') or source.code[pos:pos+5] != 'where':
        raise ValueError(f'{decl.name}: expected an explicit CalculusRule declaration')
    lines = source.text[pos+5:decl.end]
    parts = re.split(r'(?:^  |; +)(\w+)\s*:=', lines, flags=re.M)
    if parts[0].strip():
        raise ValueError(f'{decl.name}: cannot read the CalculusRule fields')
    return {key: without_lean_comments(value).strip()
            for key, value in zip(parts[1::2], parts[2::2], strict=True)}


def check_definitions(index, definitions):
    for short, expected in definitions.items():
        name = 'OSR.RubiExtension.' + short
        if name not in index:
            raise ValueError(f'{name}: missing typed Rubi definition')
        source, decl = index[name]
        written = without_lean_comments(source.text[decl.at + len(decl.short):decl.end])
        if decl.kind != 'def' or compact(written) != compact(expected):
            raise ValueError(f'{name}: differs from the typed Rubi translation')


def check_statement(index, rule, data, row):
    translated = translated_fields(data) if data is not None else None
    typed = TYPED_RULES.get(rule.id)
    schema = match_schema(rule) if translated is None and not typed else None
    if typed:
        if row['lean_real']:
            raise ValueError(f'{rule.id}: typed statement is complex-only')
        check_definitions(index, typed.DEFINITIONS)
    elif schema:
        check_definitions(index, lean_definitions(schema[1]))
    for domain in ('real', 'complex'):
        name = row['lean_' + domain]
        if domain == 'real' and not name:
            continue
        if name not in index or index[name][1].kind != 'theorem':
            raise ValueError(f'{rule.id}: no theorem {name!r}')
        source, decl = index[name]
        binders, prop = conclusion(without_lean_comments(signature(source, decl)))
        if translated is None:
            expected = typed.PROPOSITION if typed else angle_conclusion(*schema, domain)
            if binders or compact(prop) != compact(expected):
                raise ValueError(f'{name}: expected {expected}')
            continue
        m = re.fullmatch(r'([\w.]+)\.(Holds|HoldsForAllExponents|HoldsForIntegerExponentsWithHeads|HoldsOffAllCutsWithHeads)\s+(.*?)\.' + domain, prop, re.S)
        if binders or not m:
            raise ValueError(f'{name}: expected an unconditional {domain} CalculusRule proposition')
        base, holds, arg = m.groups()
        namespace, _ = source.context(decl.at)
        base = next((n for n in (base, f'{namespace}.{base}') if n in index), base)
        if base not in index:
            raise ValueError(f'{name}: no rule declaration {base}')
        fields = fields_of(*index[base])
        for key, expected in {'id': lean_str(rule.id), **translated}.items():
            if compact(fields.get(key, '[]' if key == 'substs' else '')) != compact(expected):
                raise ValueError(f'{rule.id}: {base}.{key} differs from the Rubi translation (expected {expected})')
        if fields.get('excluded', '[]') != '[]':
            raise ValueError(f'{base}: extra excluded points are not in the Rubi rule')
        if holds in ('Holds', 'HoldsForAllExponents'):
            if data['heads'] or arg:
                raise ValueError(f'{name}: missing translated head semantics')
        else:
            if arg.strip() not in {base + '.heads', base.rsplit('.', 1)[-1] + '.heads'} or base + '.heads' not in index:
                raise ValueError(f'{name}: expected {base}.heads')
            head_source, head_decl = index[base + '.heads']
            rhs = re.match(r':=\s*(\[[^\]]*\])', head_source.text[signature_end(head_source, head_decl):])
            if not rhs or compact(rhs[1]) != compact(bracket(HEADS[h][0] for h in data['heads'])):
                raise ValueError(f'{base}: translated head meanings differ')


def ledger(root):
    with (root / 'data/rubi-extension.tsv').open(newline='') as file:
        reader = csv.DictReader(file, delimiter='\t')
        if reader.fieldnames != FIELDS:
            raise ValueError('wrong Rubi extension ledger columns')
        rows = {}
        for row in reader:
            key = row['id']
            if None in row or any(not row[k] for k in FIELDS if k != 'lean_real'):
                raise ValueError(f'{key}: incomplete ledger row')
            if not re.fullmatch(KEY, key) or key in rows:
                raise ValueError(f'{key}: malformed or duplicate ledger ID')
            if not row['lean_real'] and not re.search(r'; no real: \S', row['gap']):
                raise ValueError(f'{key}: explain the absent real theorem in gap, after "; no real: "')
            if not re.fullmatch(r'not offered|offered \S+|merged', row['upstream_status']):
                raise ValueError(f'{key}: unknown upstream status')
            rows[key] = row
        if list(rows) != sorted(rows):
            raise ValueError('sort data/rubi-extension.tsv by id')
        return rows


def check(root, write=False):
    rows = ledger(root)
    entries = []
    seen = set()
    for priority, r in enumerate(read_rules(root), 90000):
        if r.id in seen or r.id not in rows or r.path.as_posix() != rows[r.id]['rubi_file']:
            raise ValueError(f'{r.id}: rules and ledger must agree one-to-one on ID and .m path')
        seen.add(r.id)
        # Optional blanks select syntax; the two-angle identities are valid on
        # their mathematical domain even when Mathematica simplifies a factor.
        if r.id in TYPED_RULES:
            TYPED_RULES[r.id].check_rubi(r)
            data = None
        else:
            data = None if match_schema(r) else translate_rule(r, pattern_domain=r.path.name not in ('4.7.m', '6.7.m'))
        entries.append((priority, r, data))
    if not seen or seen != rows.keys():
        raise ValueError(f'ledger IDs with no rule: {sorted(rows.keys() - seen)}')
    for section, module in MODULES.items():
        own = [e for e in entries if e[2] is not None and e[1].name.startswith(f'rubiExtension{section}')]
        if write and own:
            (root / module).write_text(render(own))
    index = declarations(root)
    for _, r, data in entries:
        check_statement(index, r, data, rows[r.id])
    print(f'{len(entries)} Rubi extension rules: ledger and Lean statements agree')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate the two-angle CalculusRule declarations')
    args = parser.parse_args()
    try:
        check(ROOT, args.write)
    except (ValueError, OSError) as err:
        parser.exit(1, f'{err}\n')


if __name__ == '__main__':
    main()
