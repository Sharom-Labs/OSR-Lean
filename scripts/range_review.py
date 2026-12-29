"""Range rows, condition inventory, and explicit review receipts."""
from collections import defaultdict
import csv
from dataclasses import dataclass
import re

from range_conditions import condition_indices, key
from range_labels import read_infix
from range_sampling import point_guards
from range_statements import Unsupported, tsv
from range_values import variables


@dataclass(frozen=True)
class Row:
    id: str
    kind: str
    stated: str
    real: str
    complex: str
    reason: str

    @property
    def label(self):
        return self.kind if self.stated == '-' else self.stated

    def group(self, d, real):
        if self.kind == '*':
            return frozenset(range(len(d['conditions']) + len(point_guards(d, real))))
        if self.stated == '-':
            raise Unsupported('metadata row adds no condition to test independently')
        return condition_indices(self.stated, d)


def inventory(path):
    rules = defaultdict(list)
    for raw in tsv(path):
        if len(raw) != 6:
            raise ValueError(f'expected six columns in {path}: {raw!r}')
        row = Row(*raw)
        rules[row.id].append(row)
    return rules


def denominator_copies(e):
    """Literal nonzero operands forced by an eagerly evaluated written expression."""
    if e[0] in ('app1', 'app2', 'pow'):
        if e[:2] == ('app2', 'div'):
            yield e[3]
        if e[0] == 'pow' and e[2][0] == 'int' and e[2][1] < 0:
            yield e[1]
        for a in e[2:] if e[0] != 'pow' else e[1:]:
            yield from denominator_copies(a)
    elif e[0] in ('head', 'fn'):
        for a in e[2]:
            yield from denominator_copies(a)


def exact_by_definedness(d, group, real):
    """A sufficient certificate of necessity, not a general simplifier."""
    if not group or max(group) >= len(d['conditions']):
        return None
    x = d['x']
    # A denominator can be a product. Both written factors must then be nonzero.
    def factors(e):
        if e[:2] == ('app2', 'mul'):
            yield from factors(e[2])
            yield from factors(e[3])
        else:
            yield key(e)

    expressions = (d['body'], d['result'])
    nonzero = {k for e in expressions for q in denominator_copies(e) for k in factors(q)}
    # Do not look through bind bodies: e.g. an empty sum does not evaluate its body.
    def eager(e):
        yield key(e)
        if e[0] in ('app1', 'app2', 'pow'):
            for a in e[1 if e[0] == 'pow' else 2:]:
                yield from eager(a)
        elif e[0] in ('head', 'fn'):
            for a in e[2]:
                yield from eager(a)

    needed = {k for e in expressions for k in eager(e)}
    holes = set(dict(d['integrals']))
    for i in group:
        c = d['conditions'][i]
        if variables(c) & ({x} | holes):
            return None
        if c[0] == 'ne' and c[1] == ('int', 0):
            c = ('ne', c[2], c[1])
        if c[0] == 'ne' and c[2] == ('int', 0) and key(c[1]) in nonzero:
            continue
        if c[0] == 'defined' and key(c[1]) in needed:
            continue
        if c[0] == 'offCutComplex' and real:
            continue
        return None
    return 'Necessity: each nontrivial guard is forced by a literal evaluated term or denominator of source/result.'


def dict_rows(path):
    with path.open(encoding='utf-8', newline='') as f:
        yield from csv.DictReader(f, delimiter='\t')


def text_key(s):
    s = re.sub(r'\s+', '', s.translate(str.maketrans({'≠': '!', '≥': 'G', '≤': 'L', '∈': '@', '∉': '~', 'ℤ': 'Z',
                                                      '−': '-', '[': '(', ']': ')'})))
    return s.replace('!=', '!').replace('>=', 'G').replace('<=', 'L').replace('notinZ', '~Z').replace('inZ', '@Z')


def named(st, name, aliases):
    if name.startswith('dashboard #'):
        name = name.split(': ', 1)[1]
    if name in st.layout:
        return name
    if name in st.by_name:
        return st.by_name[name]
    if not name.startswith('integration.'):
        name = 'integration.' + name
    return aliases.get(name)


def review_receipts(st, review):
    """Index prior reviews by stable rule id and condition, never by section/ordinal alone.

    A condition can have changed since the review. The caller still has to match it.
    """
    if review is None:
        return {}
    aliases = dict(tsv(st.root / 'data/names/rule-ids.tsv'))
    rows = defaultdict(list)
    for path in sorted(review.glob('cross-check-?.tsv')):
        for line, r in enumerate(dict_rows(path), 2):
            if r['verdict'] not in ('exact', 'too strict', 'counterexample wrong'):
                continue
            who = named(st, r['rule'], aliases) or r['rule']
            rows[who, r['domain']].append((f'{path.name}:{line}', r))
    # Reconciliations can resolve a review row to a different current declaration.
    # They are supplemental evidence; never use a wider theorem as if it were the original.
    for path in sorted(review.glob('*reconciliation.tsv')):
        for line, r in enumerate(dict_rows(path), 2):
            name = r.get('rule', r.get('historical_rules', ''))
            domain = {'R': 'real', 'C': 'complex'}.get(r['domain'], r['domain'])
            uid = named(st, name, aliases)
            if not uid:
                continue
            original = r.get('source') or ('cross-check-c.tsv' if path.name.startswith('chapter-1-c-') else '')
            number = r.get('line', '')
            for loc, old in rows.get((uid, domain), ()):
                if loc == f'{original}:{number}':
                    old.setdefault('reconciled', []).append(f'{path.name}:{line} ({r.get("status", "")})')
    return rows


def show(e, nested=False):
    """Render the common historical spelling, for condition identity only."""
    h, *a = e
    if h == 'var' or h == 'int' and isinstance(a[0], int):
        return str(a[0])
    if h == 'const':
        return 'π'
    if h == 'fn':
        return f'{a[0]}({", ".join(map(show, a[1]))})'
    if h == 'app1':
        return f'{a[0]}({show(a[1])})'
    if h == 'pow':
        return f'{show(a[0], True)}^{show(a[1], True)}'
    if h == 'app2':
        op, left, right = a
        if op == 'root':
            return f'sqrt({show(left)})'
        if op in ('add', 'mul', 'sub', 'div'):
            s = {'add': '+', 'mul': '*', 'sub': '-', 'div': '/'}[op].join([show(left, True), show(right, True)])
            return f'({s})' if nested else s
    if h in ('eq', 'ne', 'gt', 'ge'):
        return {'eq': '=', 'ne': '!=', 'gt': '>', 'ge': '>='}[h].join(map(show, a))
    if h in ('int', 'nint', 'rat', 'nrat', 'defined', 'offCutComplex'):
        return (f'{show(a[0], True)}'+ {'int': ' in Z', 'nint': ' notin Z', 'rat': ' in Q', 'nrat': ' notin Q'}[h]
                if h in ('int', 'nint', 'rat', 'nrat') else f'{h}({show(a[0])})')
    if h == 'or':
        return ' or '.join(map(show, a))
    return repr(e)


def legacy(st, uid, data):
    token = data.get('legacyId')
    if not token:
        return ''
    m = re.fullmatch(r'some(s)?"([^"]+)"', token)
    if not m:
        return ''
    locator = m[2]
    if m[1] and (ref := re.search(r'\{(\w+)\}', locator)):
        path = st.path(st.layout[uid][2])
        for sibling in [path, *sorted(path.parent.glob('*.lean'))]:
            if sibling.is_file() and (source := re.search(r'def\s+' + re.escape(ref[1]) + r'\s*:\s*String\s*:=\s*"([^"]+)"',
                                                         sibling.read_text(encoding='utf-8'))):
                return locator.replace(ref[0], source[1])
    return locator


def legacy_names(locator):
    if not locator or ":" not in locator:
        return []
    prefix, path = locator.split(":", 1)
    section, sep, ordinal = path.rpartition(":")
    if not sep or not ordinal.isdecimal():
        return [locator]
    kind = "r" if prefix.startswith("rubi@") else "o" if prefix == "rubi" else prefix
    return [locator, f"{kind}:{section.removesuffix('.m')}:{ordinal}"]


def prior_review(reviews, ids, domain, row, d, groups):
    if not reviews or not groups or max(groups) >= len(d['conditions']):
        return None
    # `*` is a conjunction. Do not use a receipt for one guard as a receipt for the whole conjunction.
    rendered = '; '.join(show(d['conditions'][i]) for i in sorted(groups))
    wanted = {text_key(rendered), text_key(f'({rendered})'), text_key(row.label)}
    canonical = {key(d['conditions'][i]) for i in groups}

    def same(text):
        if text_key(text) in wanted:
            return True
        try:
            return {key(c) for c in read_infix(text)} == canonical
        except Unsupported:
            return False
    for identity in ids:
        for loc, old in reviews.get((identity, domain), ()):
            for alt in old['condition'].split('; or: '):
                if same(alt):
                    if old['verdict'] == 'counterexample wrong':
                        return ('not examined', '', f'Prior witness retracted at {loc}: {old["reason"]}')
                    reconciliation = ', '.join(old.get('reconciled', ()))
                    return (old['verdict'], old['values'], f'Prior review {loc}' +
                            (f' ({reconciliation})' if reconciliation else '') + f': {old["reason"]}')
    return None
