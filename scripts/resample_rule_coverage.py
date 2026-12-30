#!/usr/bin/env python3
"""Resumable condition-directed comparison of Rubi prescriptions and proved unions."""
import argparse
from collections import Counter
from dataclasses import replace
import csv
import json
from pathlib import Path
import sqlite3

import mpmath as mp

from check_ranges import TimeBudget, time_budget
from check_rule_coverage import NUMERICAL, union
from range_sampling import local, notation, spec_value, state
from range_values import NoValue
from report_resampled_coverage import NOT_FOUND, ORIGINAL, UNKNOWN, baseline_count
from rule_coverage_empty import empty_real
from rule_coverage_inventory import inventory, load_special_cases, proven, unrestricted_original
from rule_coverage_printed import Printed, bind_integer_parts
from rule_coverage_samples import assignments_agree, chart_points, seeds
from rule_coverage_terms import Compiled


NUMERICAL += (NoValue,)

DIGITS = 44
TARGET = 20
POINTS_PER_SEED = 8
STORE_SCHEMA = '2'
BUDGETS = {'first': .55, 'second': 2.5, 'refine': 3.0, 'written': 3.0, 'concrete': 3.0, 'charts': 3.0, 'global': 3.0, 'systems': 3.0, 'fibres': 3.0, 'domains': 2.0, 'programs': 1.5, 'auxiliary': 1.5, 'irrational': 1.5, 'predicates': 1.6, 'helpers': 1.8, 'coefficients': 1.8, 'result-charts': 2.0, 'rational-charts': 1.4, 'restored': 1.3, 'guards': 1.2, 'specialized': 1.1, 'zero-match': 1.2, 'piecewise': 1.2, 'closed-helpers': 1.2, 'projected': 1.8, 'rational-fibres': 1.5, 'finite-programs': 1.5, 'closure': 1.6, 'role-maps': 1.8, 'replay-maps': 2.0,"division-roles": 2.5}
SEEDS = {'first': 18, 'second': 96, 'refine': 160, 'written': 160, 'concrete': 160, 'charts': 160, 'global': 160, 'systems': 160, 'fibres': 160, 'domains': 96, 'programs': 96, 'auxiliary': 96, 'irrational': 96, 'predicates': 128, 'helpers': 112, 'coefficients': 112, 'result-charts': 112, 'rational-charts': 96, 'restored': 96, 'guards': 96, 'specialized': 96, 'zero-match': 96, 'piecewise': 96, 'closed-helpers': 96, 'projected': 128, 'rational-fibres': 128, 'finite-programs': 128, 'closure': 128, 'role-maps': 128, 'replay-maps': 152,"division-roles": 160}


def dump(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'))


def new_result():
    return dict(cursor=0, covered=0, comparable=0, observed={}, blocked={}, leads=[], seen=[],
                status='pending', passes=[])


class Store:
    def __init__(self, path, export, overlay):
        # A second writer starting from the same cursor could replace evidence
        # already committed by the first one. Hold a separate crash-safe lease.
        self.lease = sqlite3.connect(str(path) + '.lease', timeout=0)
        try:
            self.lease.execute('BEGIN EXCLUSIVE')
        except sqlite3.OperationalError as exc:
            raise ValueError(f'cannot acquire coverage writer lease for {path}: {exc}') from exc
        self.db = sqlite3.connect(path)
        self.db.execute('CREATE TABLE IF NOT EXISTS info (signature TEXT NOT NULL)')
        files = [path / f'integration.{name}.json' for path in filter(None, (export, overlay))
                 for name in ('osr', 'fractional_powers')]
        stamps = [(str(f.resolve()), f.stat().st_size, f.stat().st_mtime_ns) for f in files]
        signature = dump([STORE_SCHEMA, stamps])
        if r := self.db.execute('SELECT signature FROM info').fetchone():
            if r[0] != signature:
                raise ValueError('store belongs to a different export snapshot or sampler schema')
        else:
            self.db.execute('INSERT INTO info VALUES (?)', (signature,))
        self.db.execute('CREATE TABLE IF NOT EXISTS coverage (family TEXT, domain TEXT, '
                        'evidence TEXT NOT NULL, PRIMARY KEY (family, domain))')
        self.db.commit()

    def get(self, family, domain):
        r = self.db.execute('SELECT evidence FROM coverage WHERE family=? AND domain=?', (family, domain)).fetchone()
        return json.loads(r[0]) if r else new_result()

    def put(self, family, domain, evidence):
        with self.db:
            self.db.execute('INSERT OR REPLACE INTO coverage VALUES (?,?,?)', (family, domain, dump(evidence)))


def trial(d, sample, group, real, full=False, check_state=True):
    if check_state and (failed := state(d, sample, real)):
        return 'written conditions fail', sorted(failed)
    obs, detail = local(d, sample, real, check_continuity=True)
    if obs != 'matches':
        return obs, detail
    env, t = sample.at_precision(d, real)
    status, reason = union(group, (d['x'], d['body']), env, sample.functions, real, t)
    if status != 'covered' and any(c[:2] == ('pred', 'audit#RationalConstant') for c in d['conditions']):
        from rule_coverage_alignment import guarded_roles
        pat, extended = guarded_roles(d['body'], d['x'], d['conditions'], env, sample.functions, real, t)
        if extended != env:
            alt, detail = union(group, pat, extended, sample.functions, real, t)
            if alt == 'covered':
                status, reason = alt, detail
    if status not in ('outside', 'covered'):
        return status, reason
    # Verify the dependence on each primitive constant, not a linear combination.
    if full:
        for h, _ in d['integrals']:
            varied = type(sample)(sample.params, sample.functions, sample.x, sample.holes | {h: '1'})
            obs, detail = local(d, varied, real, check_continuity=True)
            if obs != 'matches':
                return obs, detail
    return ('outside', {'excluded': reason, 'values': detail}) if status == 'outside' else (status, reason)


def lead_chart(d, sample, real):
    """Reject accidental contact at a point before calling it a candidate chart."""
    _, t = sample.at_precision(d, real)

    def compare(at):
        for h in (None, *(name for name, _ in d['integrals'])):
            s = at if h is None else replace(at, holes=at.holes | {h: '1'})
            k, detail = local(d, s, real, step_power=2, check_continuity=True)
            if k != 'matches':
                return k, detail
            lhs = spec_value(detail['source'])
            slopes = [spec_value(z) for z in detail['derivatives']]
            # Compare relative to the integrand, not a unit-size primitive.
            # Small but nonzero derivatives can expose a wrong coefficient.
            scale = max(abs(lhs), *(abs(z) for z in slopes), mp.mpf('1e-24'))
            if max(abs(z - lhs) for z in slopes) > mp.mpf('1e-16') * scale:
                return 'mismatch', detail
        return 'matches', detail

    def evidence(at, detail):
        return dict(x=at.x, values=detail,
                    reason='120-digit derivative check fails in the written chart')

    k, detail = compare(sample)
    if k == 'mismatch':
        return 'rejected lead', evidence(sample, detail)
    if k != 'matches':
        return 'replay unavailable', dict(reason=f'anchor: {k}', detail=detail)
    last = {}
    for exponent in (4, 6, 8, 10):
        step = mp.mpf(10) ** -exponent
        checks = {}
        for sign in (1, -1):
            other = replace(sample, x=notation(t + sign * step))
            k, detail = compare(other)
            checks[sign] = k, other, detail
        if any(k == 'mismatch' for k, _, _ in checks.values()):
            last, previous = checks, last
            for sign, (k, other, detail) in checks.items():
                # A distant comparison might be across a cut. Demand the
                # same discrepancy at a second point closer on that side.
                if k == 'mismatch' and previous.get(sign, (None,))[0] == 'mismatch':
                    return 'rejected lead', evidence(other, detail)
        elif any(k == 'matches' for k, _, _ in checks.values()):
            return 'matches', None
        else:
            last = {}
    return 'replay unavailable', dict(reason='no comparable independently displaced point')


def scan(d, group, domain, result, seconds, n, phase, *, resume=False):
    real = domain == 'real'
    # A changed evaluator can make an old, non-comparable sample useful.
    # Retry it only when there are no old comparable samples to double-count.
    reconsider = phase in ('replay-maps', 'division-roles') and not resume and not result['comparable']
    seen = set() if reconsider else set(result['seen'])
    observed, blocked = map(Counter, (result['observed'], result['blocked']))
    refine = phase not in ('first', 'second')
    coupled = phase in ('systems', 'coefficients', 'guards')
    # This pass has its own deterministic candidate order. Keep the evidence
    # and deduplication keys, but do not interpret an old cursor in this pool.
    start = 0 if refine and not resume else result['cursor']
    result['cursor'] = start
    result['status'] = 'sampling'
    try:
        with time_budget(seconds), mp.workdps(DIGITS):
            for i, (seed, recipes, points) in enumerate(seeds(d, real, n, refine=refine, coupled=coupled,
                                                          global_charts=phase in ('predicates', 'coefficients', 'guards', 'projected', 'rational-fibres', 'closure', 'role-maps', 'replay-maps', 'division-roles'))):
                offset = i * POINTS_PER_SEED
                if offset + POINTS_PER_SEED <= start:
                    continue
                sample = assignments_agree(d, seed, recipes, real, seed.x, coupled=coupled)
                try:
                    sample = bind_integer_parts(d, sample)
                    failed = state(d, sample, real)
                except NUMERICAL as exc:
                    blocked[str(exc)] += 1
                    observed['unsupported conditions'] += 1
                    result['cursor'] = offset + POINTS_PER_SEED
                    continue
                if failed:
                    for index in failed:
                        blocked['not satisfied: ' + repr(d['conditions'][index])] += 1
                    observed['written conditions fail'] += 1
                    result['cursor'] = offset + POINTS_PER_SEED
                    continue
                chosen = chart_points(d, sample, real, points, POINTS_PER_SEED, i, refine=refine,
                                      result_chart=phase in ('result-charts', 'rational-charts', 'restored', 'guards', 'specialized', 'zero-match', 'piecewise', 'closed-helpers', 'projected', 'rational-fibres', 'finite-programs', 'closure', 'role-maps', 'replay-maps', 'division-roles'))
                for j, t in enumerate(chosen):
                    cursor = offset + j
                    if cursor < start:
                        continue
                    sample.x = t
                    k = dump(sample.serialise())
                    if k in seen:
                        result['cursor'] = cursor + 1
                        continue
                    try:
                        status, reason = trial(d, sample, group, real, full=True, check_state=False)
                        if status == 'outside':
                            with mp.workdps(120):
                                precise = bind_integer_parts(d, assignments_agree(d, seed, recipes, real, t, coupled=coupled))
                                k2, detail = trial(d, precise, group, real, full=True)
                                if k2 == 'outside':
                                    chart, diagnostic = lead_chart(d, precise, real)
                                    if chart != 'matches':
                                        k2, detail = chart, diagnostic
                                if k2 == 'outside':
                                    signature = (detail['excluded'], d['omitted_selectors'])
                                    if not any((a['excluded'], a['selectors']) == signature for a in result['leads']):
                                        result['leads'].append(dict(sample=precise.serialise(), digits=120,
                                                                    selectors=d['omitted_selectors'], **detail))
                                else:
                                    status, reason = 'outside replay ' + k2, detail
                    except NUMERICAL as exc:
                        status, reason = 'unsupported', str(exc)
                    observed[status] += 1
                    if status in ('covered', 'outside'):
                        result['comparable'] += 1
                        result['covered'] += status == 'covered'
                    else:
                        if isinstance(reason, dict) and status == 'unknown':
                            for uid, why in reason.items():
                                blocked[f'{uid}: {why}'] += 1
                        elif isinstance(reason, dict) and reason.get('reason'):
                            blocked[reason['reason']] += 1
                        elif isinstance(reason, str) and reason:
                            blocked[reason] += 1
                        elif status == 'mismatch' and isinstance(reason, dict):
                            blocked['printed derivative differs from the source at a sampled point'] += 1
                            result.setdefault('mismatch', dict(sample=sample.serialise(), values=reason, digits=DIGITS))
                    result['cursor'] = cursor + 1
                    seen.add(k)
                    if result['comparable'] >= TARGET:
                        result['status'] = 'target'
                        return
            result['status'] = 'pool exhausted'
    except TimeBudget:
        result['status'] = 'budget exhausted'
    finally:
        result['passes'].append([phase, result['status'], start, result['cursor']])
        result['observed'], result['blocked'], result['seen'] = dict(observed), dict(blocked), sorted(seen)


def build_source(printed, family, records):
    reasons = []
    for uid in family.records:
        try:
            return printed.statement(records[uid]['legacy_id'], allow_selectors=True)
        except NUMERICAL as exc:
            if str(exc) not in reasons:
                reasons.append(str(exc))
    _, path, n = family.locators[0]
    release = family.source == 'release index'
    try:
        return printed.statement_at(path, n, release, allow_selectors=True)
    except NUMERICAL as exc:
        raise ValueError('; '.join(dict.fromkeys([*reasons, str(exc)]))) from exc


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('export', type=Path)
    p.add_argument('previous', type=Path)
    p.add_argument('store', type=Path)
    p.add_argument('--overlay', type=Path)
    p.add_argument('--layout', type=Path, help='layout saved with an older export snapshot')
    p.add_argument('--shard', choices=('1/2', '2/2'))
    p.add_argument('--pass', dest='phase', choices=tuple(BUDGETS), default='first')
    p.add_argument('--seconds', type=float)
    p.add_argument('--limit', type=int)
    p.add_argument('--resume-budget', action='store_true',
                   help='resume the same pool after its most recent budget exhaustion')
    p.add_argument('--first-budget-only', action='store_true',
                   help='run a second portion only for rows that exhausted the first budget and have not been retried')
    p.add_argument('--family-file', type=Path)
    p.add_argument('--focus', type=Path, help='only unevaluable domains in this newer coverage table')
    p.add_argument('--below-samples', type=int, metavar='N',
                   help='skip baseline rows with at least N comparable samples')
    p.add_argument('--weak-only', action='store_true', help='prioritize baseline rows with no evaluation')
    a = p.parse_args()
    if a.first_budget_only and a.phase != 'second':
        p.error('--first-budget-only requires --pass second')
    budget = a.seconds if a.seconds is not None else BUDGETS[a.phase]
    if not 0 < budget <= 5:
        p.error('per-domain budget must be positive and at most five seconds')
    families, _, records = inventory(a.export, a.overlay, a.layout)
    with a.previous.open(newline='') as f:
        prev = {(r['original rule'], r['domain']): r for r in csv.DictReader(f, delimiter='\t')}
    focus = None
    if a.focus is not None:
        with a.focus.open(newline='') as f:
            focus = {(r['original rule'], r['domain']) for r in csv.DictReader(f, delimiter='\t')
                     if r['verdict'] == UNKNOWN}
    special = load_special_cases()
    store, printed = Store(a.store, a.export, a.overlay), Printed()
    if a.shard:
        families = families[int(a.shard[0])-1::2]
    if a.family_file:
        wanted = set(a.family_file.read_text().splitlines())
        families = [g for g in families if g.name in wanted]
    outcomes, handled = Counter(), 0
    for g in families:
        for domain in ('real', 'complex'):
            if focus is not None and (g.name, domain) not in focus:
                continue
            if a.weak_only and prev.get((g.name, domain), {}).get('verdict') != UNKNOWN:
                continue
            if old := prev.get((g.name, domain)):
                if a.below_samples is not None and baseline_count(old) >= a.below_samples:
                    continue
                if old['verdict'] in ('gap', ORIGINAL) or (
                        not a.first_budget_only and old['verdict'] == NOT_FOUND and baseline_count(old) >= TARGET):
                    continue
            d = store.get(g.name, domain)
            if a.first_budget_only and (len(d['passes']) != 1 or d['passes'][0][:2] != ['first', 'budget exhausted']):
                continue
            resume = bool(a.resume_budget and d['passes'] and
                          d['passes'][-1][:2] == [a.phase, 'budget exhausted'])
            if d['status'] in ('target', 'original', 'empty real chart') or (
                    any(k[0] == a.phase for k in d['passes']) and not resume):
                continue
            if a.phase != 'first' and not d['passes']:
                continue
            if a.phase == 'written' and d['comparable'] and not d['leads']:
                continue
            variants = [uid for uid in g.records if proven(records[uid], domain)]
            if not variants:
                if a.phase == 'first' and old and old['verdict'] == UNKNOWN:
                    detail = (f'No certified {domain} statement among: ' + ', '.join(g.records)
                              if g.records else 'No migrated statement for this written rule in the export')
                    d.update(status='no proved variant', blocked={detail: 1})
                    d['passes'].append(['first', d['status'], 0, 0])
                    store.put(g.name, domain, d)
                    outcomes[d['status']] += 1
                    handled += 1
                    if a.limit and handled >= a.limit:
                        print(handled, dict(outcomes), flush=True)
                        return
                continue
            if original := next((u for u in variants if unrestricted_original(u, domain, records, special)), None):
                d.update(status='original', original=original)
                store.put(g.name, domain, d)
                continue
            try:
                group = []
                for uid in variants:
                    try:
                        compiled = Compiled(records[uid], align_roles=True)
                    except NUMERICAL as exc:
                        compiled = str(exc)
                    group.append((uid, compiled))
                source = build_source(printed, g, records)
                # Optional concrete program fibres are strict subsets; their
                # emptiness cannot settle the whole written condition set.
                cert = (empty_real(source['conditions']) if domain == 'real' and
                        not source['restricted_program'] and all(n.startswith('nonzero: ') for n in source['shapes']) and
                        not d['comparable'] and not d['leads'] and not (old and baseline_count(old)) else None)
                if cert is not None:
                    d.update(status='empty real chart', empty_certificate=cert)
                    d['passes'].append([a.phase, d['status'], d['cursor'], d['cursor']])
                else:
                    scan(source, group, domain, d, budget, SEEDS[a.phase], a.phase, resume=resume)
            except NUMERICAL as exc:
                d['status'], d['blocked'] = 'no written evaluator', {str(exc): 1}
                d['passes'].append([a.phase, d['status'], 0, 0])
            outcomes[d['status']] += 1
            handled += 1
            store.put(g.name, domain, d)
            if handled % 100 == 0:
                print(handled, dict(outcomes), flush=True)
            if a.limit and handled >= a.limit:
                print(handled, dict(outcomes), flush=True)
                return
    print(handled, dict(outcomes), flush=True)


if __name__ == '__main__':
    main()
