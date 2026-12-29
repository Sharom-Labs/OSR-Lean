"""Use the dashboard's Rubi identity and the certified export's proof domains."""
from collections import Counter, defaultdict
from dataclasses import dataclass, field
import json

from extra_conditions import added_text, head, is_strengthened, variables
from range_statements import ROOT, Statements, tsv
from rule_names import variant_of
from status_inventory import exponent_class, load_rules, load_special_cases, parse_legacy, section_key, split_section


@dataclass
class Family:
    locators: list = field(default_factory=list)
    records: list = field(default_factory=list)
    source: str = ""
    work_locators: list = field(default_factory=list)
    disambiguate: bool = False

    @property
    def section(self):
        return split_section(self.locators[0][1])[0]

    @property
    def name(self):
        edition, path, ordinal = self.locators[0]
        name = f'{edition}:{path}:{ordinal}'
        return f'{name} [{self.source}]' if self.disambiguate else name


def vendor_families():
    """Canonical full forms (including tests and RHS), not equal-looking ordinals."""
    table = {}
    seen = {}
    locators = []
    parents, sources = [], []

    def root(i):
        while i != parents[i]:
            parents[i] = parents[parents[i]]
            i = parents[i]
        return i

    for release, file in [(True, 'rubi-release-rules.tsv'), (False, 'rubi-rules.tsv')]:
        for path, n, edition, canonical, _ in load_rules(ROOT / 'data' / file):
            i = len(locators)
            table[path, n, release] = i
            locators.append((edition, path, n))
            parents.append(i)
            sources.append('release index' if release else 'archive index')
            for k in canonical:
                if k in seen:
                    a, b = root(i), root(seen[k])
                    parents[max(a, b)] = min(a, b)
                else:
                    seen[k] = i
    groups = defaultdict(Family)
    by_locator = {loc: groups[root(i)] for loc, i in table.items()}
    for i, loc in enumerate(locators):
        g = groups[root(i)]
        g.locators.append(loc)
        version, path, ordinal = loc
        kind = 'r' if sources[i] == 'release index' else 'o' if version == '4.16.1' else 'l'
        g.work_locators.append(f'{kind}:{split_section(path)[0]}:{ordinal}')
        if not g.source:
            g.source = sources[i]
    counts = Counter(g.name for g in groups.values())
    for g in groups.values():
        g.disambiguate = counts[g.name] > 1
    assert len({g.name for g in groups.values()}) == len(groups), 'nonunique legacy locator'
    return by_locator, sorted(groups.values(), key=lambda g: (section_key(g.locators[0][1]), g.locators[0]))


def certified(records):
    return {v['domain'] for v in records if v['status'] == 'proved' and v.get('certified')}


def inventory(directory, overlay=None, layout_path=None):
    """An overlay is a focused compiled export, not inferred theorem availability."""
    layout = Statements().layout if layout_path is None else {r[0]: r for r in tsv(layout_path) if r[0] != "id"}
    by_locator, families = vendor_families()
    rules, full = {}, {}
    for path in filter(None, (directory, overlay)):
        for r in json.loads((path / 'integration.osr.json').read_bytes())['rules']:
            if r['id'] in layout:
                for k in ('description', 'symbols', 'provenance', 'profiles', 'variables'):
                    r.pop(k, None)
                rules[r['id']] = r
                full.pop(r['id'], None)
        for r in json.loads((path / 'integration.fractional_powers.json').read_bytes())['records']:
            full[r['id']] = certified(r['verification'])
    if missing := layout.keys() - rules.keys():
        raise ValueError(f'export is missing {len(missing)} declarations; first: {min(missing)}')
    by_uid = {}
    for uid, r in rules.items():
        loc = parse_legacy(r['legacy_id'])
        if loc not in by_locator:
            raise ValueError(f'{uid}: no vendored Rubi family for {r["legacy_id"]}')
        family = by_locator[loc]
        by_uid[uid] = family
        family.records.append(uid)
        r['full'] = sorted(full.get(uid, ()))
        r['integer'] = sorted(certified(r.pop('verification')) - set(r['full']))
    return families, by_uid, rules


def point_restriction(condition, real):
    op = head(condition)
    if op in ('or', 'and'):
        return any(point_restriction(c, real) for c in condition['arguments'])
    return (op == 'away_from_zeros' or
            op in ('off_cut_real', 'off_cut_real_thin') and real or
            op == 'off_cut_complex' and not real and
            any(v['name'] in variables(c['object']) for c in condition['arguments']
                if c['kind'] == 'OMBIND' for v in c['variables']))


def unrestricted_original(uid, domain, rules, special):
    r = rules[uid]
    if not proven(r, domain) or (uid, 'R' if domain == 'real' else 'C') in special:
        return False
    if variant_of(uid, rules) or 'Corrected' in uid or is_strengthened(r) or added_text(r, domain[0].upper()):
        return False
    if any(point_restriction(c, domain == 'real') for c in r['conditions']):
        return False
    return domain in r['full'] or exponent_class(r) in ('literal', 'forced')


def proven(r, domain):
    return domain in r['full'] or domain in r['integer']
