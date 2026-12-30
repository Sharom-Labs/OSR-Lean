#!/usr/bin/env python3
"""Replay printed-form leads against a certified export and route condition work."""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path

import mpmath as mp

from check_ranges import TimeBudget, time_budget
from range_sampling import Sample
from resample_rule_coverage import NUMERICAL, build_source, lead_chart, trial
from rule_coverage_inventory import inventory, proven
from rule_coverage_printed import Printed, bind_integer_parts
from rule_coverage_terms import Compiled


def owner(locator):
    sec = locator.split(':')[1].split('.')
    if sec[:2] in (['1', '1'], ['1', '2']):
        return 'D'
    if sec[:2] in (['1', '3'], ['1', '4']) or sec[0] in tuple('23456789'):
        return 'B'
    return 'A'


def condition_families(families, rows):
    # Resolve each exact work-board locator to the canonical full-form family.
    lookups = defaultdict(set)
    for family in families:
        for locator in family.work_locators:
            lookups[locator].add(family.name)
    work = defaultdict(set)
    for row in rows:
        loc = row['rule']
        for family in lookups[loc]:
            work[family, row['domain']].add(loc)
    return work


def replay(lead, printed, family, records, *, seconds=4):
    domain = lead['domain']
    try:
        with time_budget(seconds), mp.workdps(120):
            source = build_source(printed, family, records)
            raw = lead['sample'] if 'sample' in lead else json.loads(lead['evidence'])
            sample = bind_integer_parts(source, Sample.from_dict(raw))
            group = []
            for uid in family.records:
                if not proven(records[uid], domain):
                    continue
                try:
                    compiled = Compiled(records[uid], align_roles=True, max_matches=8192)
                except NUMERICAL as exc:
                    compiled = str(exc)
                group.append((uid, compiled))
            real = domain == 'real'
            verdict, detail = trial(source, sample, group, real, full=True)
            if verdict in ('covered', 'outside'):
                quality, diagnostic = lead_chart(source, sample, real)
                if quality != 'matches':
                    return quality, diagnostic, source['omitted_selectors']
            if verdict == 'outside':
                env, t = sample.at_precision(source, real)
                failures = {}
                for uid, compiled in group:
                    exclusions = []
                    if compiled.covers((source['x'], source['body']), env, sample.functions,
                                       real, t, exclusions=exclusions):
                        raise ValueError(f'inconsistent exclusion for {uid}')
                    failures[uid] = list({json.dumps(c): c for c in exclusions}.values())
                detail['failed_exported_tests'] = failures
            return verdict, detail, source['omitted_selectors']
    except TimeBudget:
        return 'replay unavailable', f'{seconds:g}-second replay budget exhausted', lead.get('selectors', [])
    except NUMERICAL as exc:
        return 'replay unavailable', str(exc), lead.get('selectors', [])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('export', 'leads', 'condition_reviews', 'output'):
        p.add_argument(name, type=Path)
    p.add_argument('--layout', type=Path)
    p.add_argument('--overlay', type=Path)
    p.add_argument('--seconds', type=float, default=4, help='maximum seconds per lead')
    a = p.parse_args()
    if not 0 < a.seconds <= 20:
        p.error('per-lead replay budget must be positive and at most 20 seconds')
    families, _, records = inventory(a.export, a.overlay, a.layout)
    families = {g.name: g for g in families}
    with a.condition_reviews.open(newline='') as f:
        work = condition_families(families.values(), csv.DictReader(f, delimiter='\t'))
    counts, printed = Counter(), Printed()
    with a.leads.open() as source, a.output.open('w') as dest:
        for lead in map(json.loads, source):
            key = (lead['rule'], lead['domain'])
            verdict, detail, selectors = replay(lead, printed, families[key[0]], records, seconds=a.seconds)
            locators = sorted(work[key])
            owners = sorted({owner(loc) for loc in locators}) or ['A']
            lead.update(owners=owners, extra_condition_ids=locators,
                        replay_120=verdict, replay_detail=detail, selectors=selectors,
                        qualification='Rubi may not use the rule here' if selectors else '')
            dest.write(json.dumps(lead) + '\n')
            counts[','.join(owners), verdict] += 1
    for (owners, verdict), n in sorted(counts.items()):
        print(f'{owners} {verdict}: {n}')


if __name__ == '__main__':
    main()
