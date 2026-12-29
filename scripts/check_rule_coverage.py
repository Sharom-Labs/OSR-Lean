#!/usr/bin/env python3
"""Search for local validity outside the union of certified Rubi variants.

The search emits numerical candidates, never a confirmed gap. A missing guard
interpretation or unclear pattern correspondence cannot exclude a theorem.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import argparse
import csv
import json
import random

import mpmath as mp

from check_ranges import TimeBudget, time_budget
from range_sampling import Sample, examples, local, notation, parts, symbols, walk
from range_statements import Statements, Unsupported
from range_values import IRRATIONAL, Function, variables
from rule_coverage_inventory import inventory, load_special_cases, proven, unrestricted_original
from rule_coverage_terms import Compiled, pattern, writeup
from rule_names import DOMAINS, variant_of


NUMERICAL = (Unsupported, KeyError, TypeError, ValueError, IndexError, ZeroDivisionError, OverflowError)


def old_samples(path, by_uid):
    out = defaultdict(lambda: defaultdict(list))
    with path.open(newline='') as f:
        for i, row in enumerate(csv.DictReader(f, delimiter='\t'), 2):
            if 'SUSPECT outside local match' in row['reason']:
                uid, dom, sample = (row[k] for k in ('id', 'domain', 'witness point'))
                out[by_uid[uid].name][uid, dom, sample].append(i)
    return out


def profile(d):
    """Concentrate on scale/zero choices, equal independent orders and fixed phases."""
    pars, fs = symbols(d)
    x = d['x']
    var = ('var', x)
    powers = sorted({k for e in walk(d['body']) if e[0] == 'pow' for k in variables(e[2])} & set(pars))
    coeffs = sorted(set(pars) - set(powers))
    return pars, fs, x, var, powers, coeffs


def borders(d, real):
    pars, fs, x, var, powers, coeffs = profile(d)
    holes = {h: '1' for h, _ in d['integrals']}
    arities = {e[1]: len(e[2]) for e in walk(parts(d)) if e[0] == 'fn'}
    if any(arities[f] == 1 for f in fs):
        # Nonconstant inner function at a stationary point away from x=0.
        shifted = ('app2', 'sub', var, ('int', 1))
        stationary = Function(x, ('app2', 'add', ('int', 2), ('pow', shifted, ('int', 2))))
        yield Sample(dict.fromkeys(pars, '1'),
                     {f: stationary if arities[f] == 1 else 1 for f in fs}, '1', holes)
    for k in ['1', '0', '1/2', '-1/2', '-1', '2']:
        for t in ('0.71', '-0.63'):
            yield Sample(dict.fromkeys(pars, k), dict.fromkeys(fs, 1), t, holes)
    for s in examples(d, real, 4):
        yield Sample(s.params, {f: v if arities[f] == 1 else 1 for f, v in s.functions.items()},
                     s.x, s.holes, s.boundary)
    rng = random.Random(79)
    for i in range(14):
        ps = dict.fromkeys(pars, '1')
        if powers:
            ps[rng.choice(powers)] = ('1/2', '-1/2', '0', '2')[i % 4]
        if coeffs:
            ps[coeffs[i % len(coeffs)]] = ('0', '-2', ['1', '1'] if not real else '-1')[i % 3]
        func = [1, Function(x, var), Function(x, ('app2', 'add', ('int', 2), ('pow', var, ('int', 2))))][i % 3]
        t = ['0.71', '0.2'] if not real and i % 2 else ('0.71' if i % 3 else '-0.63')
        yield Sample(ps, {f: func if arities[f] == 1 else 1 for f in fs}, t, holes)


def union(variants, pat, env, fs, real, t):
    unknown, excluded = {}, []
    for uid, compiled in variants:
        try:
            if isinstance(compiled, str):
                raise Unsupported(compiled)
            if compiled.covers(pat, env, fs, real, t):
                return 'covered', uid
            excluded.append(uid)
        except NUMERICAL as exc:
            unknown[uid] = str(exc)
    if unknown:
        return 'unknown', unknown
    return 'outside', excluded


def case(d, s, dom, group, saved=False):
    real = dom == 'real'
    work = 120 if saved else 40
    with mp.workdps(work):
        env, t = s.at_precision(d, real)
        k, info = union(group, (d['x'], d['body']), env, s.functions, real, t)
        if k != 'outside' and not saved:
            return k, info, None
        obs, detail = local(d, s, real, respect_cuts=False)
    if obs != 'matches':
        return 'replay ' + obs if saved else obs, {'union': k, 'test': info}, None
    if k != 'outside':
        return k, info, None
    with mp.workdps(180):
        env, t = s.at_precision(d, real)
        k, info = union(group, (d['x'], d['body']), env, s.functions, real, t)
        if k != 'outside':
            return k, info, None
        obs, detail = local(d, s, real, respect_cuts=False)
        if obs != 'matches':
            return obs, info, None
        return 'candidate', info, dict(sample=s.serialise(), point=notation(t),
                                       parameters={p: notation(z) for p, z in env.items() if p not in (None, IRRATIONAL)},
                                       evidence=detail)


class Audit:
    def __init__(self, records):
        self.st = Statements()
        self.records = records
        self.special = load_special_cases()

    @lru_cache(256)
    def compile(self, uid):
        try:
            return Compiled(self.records[uid])
        except NUMERICAL as exc:
            return str(exc)

    @lru_cache(256)
    def statement(self, uid, saved=False):
        try:
            return self.st.rule(uid)
        except Unsupported:
            if saved:
                # Boundary numbers refer to the old source parser's condition order.
                raise
        r = self.records[uid]
        return writeup(r, *pattern(r))

    def run(self, family, old, seconds, border_seconds):
        output, seen = {}, {}
        for dom in DOMAINS:
            proved = [uid for uid in family.records if proven(self.records[uid], dom)]
            original = next((u for u in proved if unrestricted_original(u, dom, self.records, self.special)), None)
            output[dom] = dict(original=original, proved=proved, counts=Counter(), unsupported=Counter(),
                               candidates=[], replays=[], fresh=0)
            seen[dom] = set()
        compiled = {d: [(u, self.compile(u)) for u in o['proved']] for d, o in output.items() if not o['original']}

        def probe(uid, dom, sample, d, lines):
            o = output[dom]
            try:
                k, info, candidate = case(d, sample, dom, compiled[dom], bool(lines))
            except NUMERICAL as exc:
                k, info, candidate = 'unknown', str(exc), None
            o['counts'][k] += 1
            if k == 'unknown':
                o['unsupported'].update(info.values() if isinstance(info, dict) else (info,))
            if lines:
                o['replays'].append([lines, k, info])
            if candidate is not None:
                o['candidates'].append(dict(candidate, id=uid, audit_rows=lines, excluded=info))
            return k

        # Replay stored data first, with an independent sub-budget for each
        # domain so real special functions do not starve the complex run.
        n = len(compiled)
        for (_, dom, _), lines in old.items():
            if output[dom]['original']:
                output[dom]['replays'].append([lines, 'covered by the original', output[dom]['original']])
        if not n or not family.records:
            return output
        for dom in compiled:
            o = output[dom]
            try:
                with time_budget(seconds * .8 / n):
                    for (uid, area, raw), lines in old.items():
                        if area != dom:
                            continue
                        try:
                            d = self.statement(uid, saved=True)
                            sample = Sample.from_dict(json.loads(raw))
                        except NUMERICAL as exc:
                            o['replays'].append([lines, 'unknown', str(exc)])
                            o['unsupported'][str(exc)] += 1
                            continue
                        probe(uid, dom, sample, d, lines)
                        seen[dom].add(tuple(lines))
            except TimeBudget:
                o['unsupported']['stored replay budget exhausted'] += 1
            for (_, area, _), lines in old.items():
                if area == dom and tuple(lines) not in seen[dom] and not any(lines == r[0] for r in o['replays']):
                    o['replays'].append([lines, 'unknown', 'stored replay budget exhausted'])
            # Try the original and a few different written formulas. Do not spend
            # the budget re-evaluating a variant with identical source and result.
            try:
                with time_budget(min(border_seconds, seconds * (.2 if old else 1)) / n):
                    ordered = sorted(family.records, key=lambda u: (bool(variant_of(u, self.records)), u))
                    sources = []
                    known = set()
                    for uid in ordered:
                        try:
                            d = self.statement(uid)
                        except NUMERICAL as exc:
                            o['unsupported'][str(exc)] += 1
                            continue
                        key = repr((d['body'], d['result'], d['integrals'], d['substs']))
                        if key not in known:
                            known.add(key)
                            sources.append((uid, d, borders(d, dom == 'real')))
                    saved_candidates = len(o['candidates'])
                    for _ in range(26):
                        for uid, d, candidates in sources:
                            if len(o['candidates']) >= saved_candidates + 6:
                                break
                            s = next(candidates, None)
                            if s is not None:
                                probe(uid, dom, s, d, [])
                                o['fresh'] += 1
            except TimeBudget:
                o['unsupported']['border sampling budget exhausted'] += 1
        return output


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('export', type=Path)
    p.add_argument('old_review', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('--overlay', type=Path)
    p.add_argument('--shard', choices=('1/2', '2/2'))
    p.add_argument('--seconds', type=float, default=5)
    p.add_argument('--border-seconds', type=float, default=.24)
    p.add_argument('--families', type=Path, help='one canonical family key per line')
    p.add_argument('--chapter', help='select this chapter or section for a small run')
    a = p.parse_args()
    if not 0 < a.seconds <= 5 or not 0 < a.border_seconds <= 5:
        p.error('per-family budget must be between zero and five seconds')
    families, by_uid, records = inventory(a.export, a.overlay)
    samples = old_samples(a.old_review, by_uid)
    if a.families:
        wanted = set(a.families.read_text().splitlines())
        if unknown := wanted - {g.name for g in families}:
            p.error(f"unknown canonical family: {min(unknown)}")
        families = [g for g in families if g.name in wanted]
    if a.chapter:
        families = [f for f in families if f.section == a.chapter or f.section.startswith(a.chapter + '.')]
    if a.shard:
        families = families[int(a.shard[0]) - 1::2]
    audit = Audit(records)
    counts = Counter()
    with a.output.open('w') as f:
        for g in families:
            r = audit.run(g, samples[g.name], a.seconds, a.border_seconds)
            counts.update([(dom, len(o['candidates']) != 0, bool(o['original'])) for dom, o in r.items()])
            f.write(json.dumps(dict(family=g.name, section=g.section, locators=g.locators, domains=r)) + '\n')
            f.flush()
    print(counts)


if __name__ == '__main__':
    main()
