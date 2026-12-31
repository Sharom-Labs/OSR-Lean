#!/usr/bin/env python3
"""Screen OSR integration conditions against the current written Lean statements.

Install mpmath, then run `python3 scripts/check_ranges.py --output screening.tsv`.
This is a single-process numerical search. A numerical hit is emitted as `not examined`
with a witness and a suspicion to review; neither a hit nor silence proves a verdict.
`--replay` evaluates a saved sample at new precision without rounding its input again.
"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import csv
import json
from pathlib import Path
import signal
import sys
import time

import mpmath as mp

from range_review import exact_by_definedness, inventory, legacy, legacy_names, prior_review, review_receipts, show
from range_sampling import Sample, Scan, local, point_guards, scan, state, witness_json
from range_statements import ROOT, Statements, Unsupported


HEADER = ('id', 'domain', 'condition', 'verdict', 'witness point', 'reason')
DOMAINS = ('real', 'complex')


class TimeBudget(Exception):
    pass


@contextmanager
def time_budget(seconds):
    """Stop after so many seconds of processor time, however busy the machine is."""
    def expire(*_):
        raise TimeBudget

    old = signal.signal(signal.SIGPROF, expire)
    signal.setitimer(signal.ITIMER_PROF, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)
        signal.signal(signal.SIGPROF, old)


def emit(row, domain, d, verdict='not examined', witness='', reason=''):
    condition = row.label
    if row.kind == '*' and d is not None:
        real = domain == 'real'
        condition = '; '.join([*map(show, d['conditions']),
                               *(f'{kind}({show(e)})' for kind, e in point_guards(d, real))]) or '(no written guard)'
    if row.kind == 'written' and getattr(row, domain).startswith('sufficient'):
        necessity = {'exact': 'necessary', 'too strict': 'not necessary'}.get(verdict, 'not established')
        reason = f'Written sufficiency row, necessity {necessity}. {reason}'
    return row.id, domain, condition, verdict, witness, f'{row.kind}: {reason}'


def rule_report(st, uid, rows, reviews, digits, samples, seconds, domains):
    ready = {}
    result = {}
    d = None
    start = time.process_time()
    try:
        with time_budget(seconds):
            d = st.rule(uid)
            identities = [uid]
            if reviews:
                _, source = st.source(uid)
                if 'legacyId :=' in source:
                    identities.extend(legacy_names(legacy(st, uid, d)))
            for domain in domains:
                real = domain == 'real'
                groups = {}
                for i, row in enumerate(rows):
                    try:
                        group = row.group(d, real)
                    except Unsupported as exc:
                        ready[i, domain] = emit(row, domain, d, reason=str(exc))
                        continue
                    groups[i] = group
                    if receipt := prior_review(reviews, identities, domain, row, d, group):
                        ready[i, domain] = emit(row, domain, d, *receipt)
                todo = {g for i, g in groups.items() if (i, domain) not in ready and g}
                # Still check inside for a rule with a settled outside verdict, if it has
                # another unresolved row. Avoid stale historical formulas entirely.
                if any(i not in groups or (i, domain) not in ready for i in range(len(rows))):
                    end = start + seconds * (domains.index(domain) + 1) / len(domains)
                    ans = Scan()
                    result[domain] = (ans, groups)
                    scan(d, real, todo, samples, digits, end, ans)
    except TimeBudget:
        gap = 'five-second per-rule budget exhausted' if seconds == 5 else f'{seconds:g}-second per-rule budget exhausted'
    except (Unsupported, TypeError, ValueError, IndexError, OSError) as exc:
        gap = f'cannot examine statement: {exc}'
    else:
        gap = ''
    for domain in domains:
        scan_result, groups = result.get(domain, (None, {}))
        for i, row in enumerate(rows):
            if scan_result is not None and scan_result.inside_failure is not None and (i, domain) not in ready:
                yield emit(row, domain, d, witness=witness_json(scan_result.inside_failure),
                           reason='SUSPECT inside failure; high-precision numerical replay, not a confirmed counterexample.')
            elif (i, domain) in ready:
                yield ready[i, domain]
            elif scan_result is None:
                yield emit(row, domain, d, reason=gap or 'no unresolved parameter guard')
            elif group := groups.get(i):
                if group in scan_result.outside:
                    yield emit(row, domain, d, witness=witness_json(scan_result.outside[group]),
                               reason='SUSPECT outside local match; high-precision numerical replay, not a proof of widening.')
                elif proof := exact_by_definedness(d, group, domain == 'real'):
                    if scan_result.counts['inside matches']:
                        yield emit(row, domain, d, verdict='exact', reason=proof + ' ' + scan_result.reason())
                    else:
                        yield emit(row, domain, d, reason=proof + ' Inside not examined. ' + scan_result.reason())
                else:
                    yield emit(row, domain, d, reason='; '.join(filter(None, (scan_result.reason(), gap))))
            else:
                yield emit(row, domain, d, reason='No parameter guard in the written statement. ' + scan_result.reason())


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    p.add_argument('rules', nargs='*', help='limit the run to these current rule ids')
    p.add_argument('--root', type=Path, default=ROOT, help='checkout or fixture directory')
    p.add_argument('--review', type=Path, help='directory containing prior cross-checks and reconciliation receipts')
    p.add_argument('--output', type=Path, help='write TSV here (default: stdout)')
    p.add_argument('--domain', choices=DOMAINS, action='append', help='restrict domain (default: both)')
    p.add_argument('--samples', type=int, default=24, help='number of deterministic parameter assignments per domain')
    p.add_argument('--digits', type=int, default=120, help='precision used to replay candidate witnesses (at least 120)')
    p.add_argument('--seconds', type=float, default=5, help='hard combined budget per rule (at most 5 seconds)')
    p.add_argument('--shard', choices=('1/2', '2/2'), help='run one of two disjoint shards; each run is serial')
    p.add_argument('--replay', type=Path, help='replay one JSON sample; give one rule and one domain')
    a = p.parse_args(argv)
    if not 0 < a.seconds <= 5 or a.digits < 120 or a.samples < 1:
        p.error('require 0 < seconds <= 5, digits >= 120 and samples >= 1')
    st = Statements(a.root)
    domains = tuple(dict.fromkeys(a.domain or DOMAINS))
    if a.replay:
        if len(a.rules) != 1 or len(domains) != 1:
            p.error('--replay requires one rule id and one --domain')
        try:
            with mp.workdps(a.digits), time_budget(a.seconds):
                d = st.rule(a.rules[0])
                w = Sample.from_dict(json.loads(a.replay.read_text(encoding='utf-8')))
                real = domains[0] == 'real'
                false = state(d, w, real)
                status, values = local(d, w, real, respect_cuts=not false)
                print(witness_json({'excluded conditions': sorted(false), 'observation': status, 'values': values}))
        except (Unsupported, TimeBudget) as exc:
            p.exit(2, f'not examined: {exc or "time budget exhausted"}\n')
        return 0
    inv = inventory(a.root / 'data/condition-ranges.tsv')
    rules = list(dict.fromkeys(a.rules)) if a.rules else list(inv)
    if absent := set(rules) - set(inv):
        p.error(f'no condition-range rows for {", ".join(sorted(absent))}')
    if a.shard:
        rules = rules[int(a.shard[0]) - 1::2]
    reviews = review_receipts(st, a.review)
    f = a.output.open('w', encoding='utf-8', newline='') if a.output else sys.stdout
    try:
        wr = csv.writer(f, delimiter='\t', lineterminator='\n')
        wr.writerow(HEADER)
        for uid in rules:
            wr.writerows(rule_report(st, uid, inv[uid], reviews, a.digits, a.samples, a.seconds, domains))
            f.flush()
    finally:
        if a.output:
            f.close()
    return 0


if __name__ == '__main__':
    sys.exit(main())
