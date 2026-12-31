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
from rubi_extension_lean_fields import Reader, canonical
from rubi_extension_angles import conclusion as angle_conclusion, lean_definitions, match_schema
import rubi_extension_exponentials as exponentials
import rubi_extension_harmonics as harmonics
import rubi_extension_lambert as lambert
import rubi_extension_reciprocal as reciprocal
import rubi_extension_split_poles as split_poles
from rubi_extension_forms import ANGLES, DEFAULT
from rubi_extension_conditional import has_conditional
import rubi_extension_logarithms as logarithms
import rubi_extension_composed_powers as composed_powers
import rubi_extension_polylogarithms as polylogarithms
import rubi_extension_three_binomials as three_binomials
import rubi_extension_trinomials as trinomials
import rubi_extension_quartic as quartic
from rubi_restated import term
from rubi_shapes import rewrite
from rubi_state.lean_terms import ff, lean_cond, lean_expr, lean_str
from rubi_state.rule_translation import translate
from rubi_state.symbols import HEADS

ROOT = Path(__file__).resolve().parents[1]
FIELDS = 'id rubi_file placement gap lean_real lean_complex measure tests upstream_status'.split()
KEY = r'integration\.rubiExtension\w+'
TYPED_RULES = {schema.ID: schema for schema in (harmonics, reciprocal, *split_poles.SCHEMAS)}
FORMS = {section: family.FORM for family in (logarithms, three_binomials, trinomials, composed_powers, quartic,
                                     polylogarithms)
         for section in family.SECTIONS} | dict.fromkeys(('4.7.m', '6.7.m'), ANGLES)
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


def nested_condition(rhs):
    """Read Rubi's `With[{…}, value /; guard]` without dropping the guard."""
    if '/;' not in rhs:
        return rhs
    depth = 0
    split = None
    text = rhs.strip()
    if text.startswith('With[{') and text.endswith(']'):
        for i, c in enumerate(text):
            if c in '([{':
                depth += 1
            elif c in ')]}':
                depth -= 1
            elif c == ',' and depth == 1:
                split = i
                break
    if split is None:
        raise ValueError('unsupported nested condition (expected one inside With)')
    value, guard = text[split+1:-1].split('/;')
    return f'{text[:split]}, Condition[{value}, {guard}]]'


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
                rhs, guards = tail.rsplit('/;', 1)
                rhs = nested_condition(rhs)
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
    guards = clauses(rule.guards)
    readings = f"extension:{rule.path.name}:{rule.id}" if any(g[0] == "RationalFunctionQ" for g in guards[1:]) else ""
    data = translate(ff(rule.pattern), ff(guards), ff(result),
                     v2=True, readings=readings, pattern_domain=pattern_domain)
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


def calculus_statement(prop, binders, domain, name):
    if not binders:
        standard = re.fullmatch(r'([\w.]+)\.(Holds|HoldsForAllExponents|HoldsForIntegerExponentsWithHeads|HoldsOffAllCutsWithHeads|HoldsForAllExponentsWithHeads)\s+(.*?)\.' + domain, prop, re.S)
        if standard and not standard[1].endswith("CalculusRule"):
            return standard.groups()
        prefix = re.fullmatch(r'(?:OSR\.Calculus\.)?CalculusRule\.HoldsForAllExponentsWithHeads\s+(\[\]|[\w.]+)\s+([\w.]+|\([\w.]+ \.[a-z]+\))\s+\.' + domain, prop)
        if prefix:
            return prefix[2], 'HoldsForAllExponentsWithHeads', prefix[1]
    raise ValueError(f'{name}: expected an unconditional {domain} CalculusRule proposition')


def check_chart_cuts(rule, fields, want):
    actual = fields.get('offCutComplex', ())
    if sorted(map(repr, map(canonical, actual))) != sorted(map(repr, want)) or fields.get('offCutReal', ()):
        raise ValueError(f'{rule.id}: extra, missing or mismatched chart cuts')


def check_fields(index, rule, data, domain, base, heads, namespace, form):
    applied = base.startswith('(') and form.applied
    if base not in index and not applied:
        raise ValueError(f'{rule.id}: no rule declaration {base}')
    expected = {'id': lean_str(rule.id), **translated_fields(data)}
    if form.constructor_fields:
        reader = Reader(index, namespace)
        fields = reader.read(base)
        if not isinstance(fields, dict):
            raise ValueError(f'{base}: expected a rule-data record')
        for key, val in expected.items():
            kind = 'conditionList' if key == 'conditions' else None
            actual = fields.get(key, () if key in ('substs', 'integrals') else None)
            wanted = reader.read(val, kind)
            if key in ('conditions', 'independent') and isinstance(actual, tuple):
                # Lists encode a conjunction and a set of constants, respectively.
                equal = sorted(map(repr, map(canonical, actual))) == sorted(map(repr, map(canonical, wanted)))
            else:
                equal = canonical(actual) == canonical(wanted)
            if not equal:
                raise ValueError(f'{rule.id}: {base}.{key} differs from the Rubi translation (expected {val})')
        check_chart_cuts(rule, fields, form.complex_cuts(rule, reader.read(expected['result'])))
        if fields.get('excluded', ()) != ():
            raise ValueError(f'{base}: extra excluded points are not in the Rubi rule')
    else:
        fields = fields_of(*index[base])
        for key, val in expected.items():
            if compact(fields.get(key, '[]' if key == 'substs' else '')) != compact(val):
                raise ValueError(f'{rule.id}: {base}.{key} differs from the Rubi translation (expected {val})')
        if fields.get('excluded', '[]') != '[]':
            raise ValueError(f'{base}: extra excluded points are not in the Rubi rule')
    if any(domain not in HEADS[h][2] for h in data['heads']):
        raise ValueError(f'{base}: a translated head has no {domain} semantics')
    if heads in ('', '[]') and not data['heads']:
        return
    if heads in (base + '.heads', base.rsplit('.', 1)[-1] + '.heads'):
        heads = base + '.heads'
    elif heads not in index:
        scope = base.rsplit('.', 1)[0]
        heads = f'{scope}.{heads}'
    if heads not in index:
        raise ValueError(f'{base}: missing translated head semantics ({heads})')
    head_source, head_decl = index[heads]
    rhs = re.match(r':=\s*(\[[^\]]*\])\s*$', without_lean_comments(head_source.text[signature_end(head_source, head_decl):head_decl.end]))
    def normalized(values):
        _, opens = head_source.context(head_decl.at)
        known = {value[0] for value in HEADS.values()}
        return sorted(next((f'{ns}.{t}' for ns in (*opens, 'OSR') if f'{ns}.{t}' in known), t)
                      for t in values)
    actual = [t.strip() for t in rhs[1][1:-1].split(',') if t.strip()] if rhs else None
    wanted_heads = form.shared_heads(rule, domain, heads, set(data['heads']))
    if actual is None or normalized(actual) != normalized(HEADS[h][0] for h in wanted_heads):
        raise ValueError(f'{base}: translated head meanings differ')


def exponential_signature(source, decl):
    # These statements contain `let … := …` at bracket depth zero.
    start = decl.at + len(decl.short)
    if match := re.search(r':=\s*by\b', source.code[start:decl.end]):
        return without_lean_comments(source.text[start:start+match.start()]).strip()
    return without_lean_comments(signature(source, decl))


def is_exponential(rule, row):
    return (any(row['lean_' + domain].startswith(exponentials.NS) for domain in ('real', 'complex'))
            or exponentials.schema(rule) is not None)


def check_exponential(index, rule, row):
    kernel = exponentials.check_rubi(rule)
    dependencies = {
        'matched_hyperbolic_sum_antiderivative': ('sumArgument', 'sumWrittenPrimitive'),
        'signed_sum_rate_one': ('sumArgument',),
        'stated_sum': ('statedSumRule', rule.name),
    }
    defs = [exponentials.NS + n for n in dependencies.get(kernel, ())]
    if kernel == 'stated_sum':
        defs += [exponentials.NS + n for n in (rule.name + '.heads',
                 'hyperbolicSumHeads' if rule.path.name == '6.7.m' else 'trigSumHeads')]
        defs += ['OSR.Calculus.CalculusRule.' + n for n in
                 ('HoldsAntiderivativeOnWrittenDomain', 'HoldsAntiderivativeOnWrittenDomainWithHeads')]
    for name in defs:
        if name not in index:
            raise ValueError(f'{rule.id}: missing exponential definition {name}')
        source, decl = index[name]
        actual = without_lean_comments(source.text[decl.at+len(decl.short):decl.end])
        if decl.kind != 'def' or compact(actual) != compact(exponentials.DEFINITIONS[name]):
            raise ValueError(f'{rule.id}: exponential definition differs: {name}')
    for domain in ('real', 'complex'):
        name = row['lean_' + domain]
        if not name:
            continue
        want = exponentials.theorem(rule, kernel, domain)
        if name != want or name not in index:
            raise ValueError(f'{rule.id}: expected the {domain} exponential kernel {want}, not {name}')
        source, decl = index[name]
        if decl.kind != 'theorem' or compact(exponential_signature(source, decl)) != compact(exponentials.SIGNATURES[name]):
            raise ValueError(f'{rule.id}: exponential kernel statement differs: {name}')


def check_lambert(index, rule, row):
    kernel = lambert.check_rubi(rule)
    if kernel == 'monomial_pullback':
        check_definitions(index, {'Lambert.' + k: v for k, v in lambert.DEFINITIONS.items()})
    for domain in ('real', 'complex'):
        name = row['lean_' + domain]
        short = f'{kernel}_holds_{domain}'
        if name != lambert.NS + short or name not in index:
            raise ValueError(f'{rule.id}: expected the {domain} Lambert W kernel {lambert.NS + short}')
        source, decl = index[name]
        expected = lambert.SIGNATURES[short]
        if decl.kind != 'theorem' or compact(exponential_signature(source, decl)) != compact(expected):
            raise ValueError(f'{rule.id}: Lambert W kernel statement differs: {name}')


def check_conditional(index, rule, row, schema):
    if schema is None:
        raise ValueError(f'{rule.id}: no typed translation for the written conditional result')
    schema.check_written(rule)
    for name, expected in schema.definitions.items():
        if name not in index:
            raise ValueError(f'{rule.id}: missing conditional chart definition {name}')
        source, decl = index[name]
        actual = without_lean_comments(source.text[decl.at+len(decl.short):decl.end])
        if decl.kind != 'def' or compact(actual) != compact(expected):
            raise ValueError(f'{rule.id}: conditional chart definition differs: {name}')
    for domain in ('real', 'complex'):
        name = row['lean_' + domain]
        expected = schema.statements.get(domain)
        if expected is None:
            if name:
                raise ValueError(f'{rule.id}: no conditional statement for the {domain} domain')
            continue
        if name != expected[0] or name not in index:
            raise ValueError(f'{rule.id}: expected the {domain} conditional theorem {expected[0]}')
        source, decl = index[name]
        if decl.kind != 'theorem' or compact(exponential_signature(source, decl)) != compact(expected[1]):
            raise ValueError(f'{rule.id}: conditional theorem statement differs: {name}')


def check_statement(index, rule, data, row, root=ROOT):
    if is_exponential(rule, row):
        check_exponential(index, rule, row)
        return
    if rule.path.name == lambert.FILE:
        check_lambert(index, rule, row)
        return
    form = FORMS.get(rule.path.name, DEFAULT)
    typed = TYPED_RULES.get(rule.id)
    if not typed and (conditional := form.conditional(rule)) is not None:
        check_conditional(index, rule, row, conditional)
        return
    if not typed and has_conditional(rule.result):
        check_conditional(index, rule, row, None)
    schema = match_schema(rule) if data is None and not typed else None
    if typed:
        if row['lean_real'] and not hasattr(typed, 'proposition'):
            raise ValueError(f'{rule.id}: typed statement is complex-only')
        check_definitions(index, typed.DEFINITIONS)
    elif schema:
        check_definitions(index, lean_definitions(schema[1]))
    for domain in ('real', 'complex'):
        name = row['lean_' + domain]
        if not name:
            continue
        if name not in index or index[name][1].kind != 'theorem':
            raise ValueError(f'{rule.id}: no theorem {name!r}')
        source, decl = index[name]
        sig = without_lean_comments(signature(source, decl))
        binders, prop = conclusion(sig)
        if data is None:
            if hasattr(typed, 'proposition'):
                expected = typed.proposition(domain)
            else:
                expected = typed.PROPOSITION if typed else angle_conclusion(*schema, domain)
            if binders or compact(prop) != compact(expected):
                raise ValueError(f'{name}: expected {expected}')
            continue
        namespace, _ = source.context(decl.at)
        if form.typed:
            expected = form.typed(root, rule, data, domain)
            if expected is None or (namespace, decl.short, compact(sig)) != (
                    expected.namespace, expected.theorem, compact(expected.signature)):
                raise ValueError(f'{name}: differs from the translated family statement')
            base, heads = expected.rule, expected.heads
        else:
            base, holds, heads = calculus_statement(prop, binders, domain, name)
            if form.holds and holds != form.holds:
                raise ValueError(f'{name}: expected the all-exponent chart statement')
            if not base.startswith('('):
                base = next((n for n in (base, f'{namespace}.{base}') if n in index), f'{namespace}.{base}')
        check_fields(index, rule, data, domain, base, heads.strip(), namespace, form)


def ledger(root):
    with (root / 'data/rubi-extension.tsv').open(newline='') as file:
        reader = csv.DictReader(file, delimiter='\t')
        if reader.fieldnames != FIELDS:
            raise ValueError('wrong Rubi extension ledger columns')
        rows = {}
        for row in reader:
            key = row['id']
            if None in row or any(row[k] is None for k in FIELDS) or any(not row[k].strip() for k in FIELDS if not k.startswith('lean_')):
                raise ValueError(f'{key}: incomplete ledger row')
            if not re.fullmatch(KEY, key) or key in rows:
                raise ValueError(f'{key}: malformed or duplicate ledger ID')
            if not (row['lean_real'].strip() or row['lean_complex'].strip()):
                raise ValueError(f'{key}: at least one Lean theorem is required')
            for domain in ('real', 'complex'):
                if not row['lean_' + domain] and not re.search(r'; no ' + domain + r':[ \t]*[^\s;]', row['gap']):
                    raise ValueError(f'{key}: explain the absent {domain} theorem in gap, after "; no {domain}: "')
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
        if is_exponential(r, rows[r.id]) or r.path.name == lambert.FILE:
            data = None
        elif r.id in TYPED_RULES:
            TYPED_RULES[r.id].check_rubi(r)
            data = None
        elif has_conditional(r.result) or FORMS.get(r.path.name, DEFAULT).conditional(r) is not None:
            data = None
        else:
            data = None if match_schema(r) else translate_rule(r, pattern_domain=FORMS.get(r.path.name, DEFAULT).pattern_domain)
        entries.append((priority, r, data))
    if not seen or seen != rows.keys():
        raise ValueError(f'ledger IDs with no rule: {sorted(rows.keys() - seen)}')
    for section, module in MODULES.items():
        own = [e for e in entries if e[2] is not None and e[1].path.name == {'04_07': '4.7.m', '06_07': '6.7.m'}[section]]
        if write and own:
            (root / module).write_text(render(own))
    index = declarations(root)
    for _, r, data in entries:
        check_statement(index, r, data, rows[r.id], root)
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
