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
from resample_rule_coverage import NUMERICAL, build_source, trial
from rule_coverage_inventory import inventory, proven, vendor_families
from rule_coverage_printed import Printed, bind_integer_parts
from rule_coverage_terms import Compiled
from status_inventory import split_section


def owner(locator):
    sec = locator.split(':')[1].split('.')
    if sec[:2] in (['1', '1'], ['1', '2']):
        return 'D'
    if sec[:2] in (['1', '3'], ['1', '4']) or sec[0] in tuple('23456789'):
        return 'B'
    return 'A'


def condition_families(by_locator, rows):
    # Keep release, 4.16.1, and later list numbering separate, then follow
    # the canonical full-form identity across all the locators of the family.
    lookups = defaultdict(set)
    for (path, n, release), family in by_locator.items():
        versions = [v for v, p, i in family.locators if (p, i) == (path, n)]
        if not release:
            versions = [v for v in versions if v != '4.17.3.0']
        for version in versions:
            kind = 'r' if release else 'o' if version == '4.16.1' else 'l'
            lookups[f'{kind}:{split_section(path)[0]}:{n}'].add(family.name)
    work = defaultdict(set)
    for row in rows:
        loc = row['rule']
        for family in lookups[loc]:
            work[family, row['domain']].add(loc)
    return work


def replay(lead, printed, family, records):
    domain = lead['domain']
    try:
        with time_budget(4), mp.workdps(120):
            source = build_source(printed, family, records)
            raw = lead['sample'] if 'sample' in lead else json.loads(lead['evidence'])
            sample = bind_integer_parts(source, Sample.from_dict(raw))
            group = []
            for uid in family.records:
                if not proven(records[uid], domain):
                    continue
                try:
                    compiled = Compiled(records[uid], align_roles=True)
                except NUMERICAL as exc:
                    compiled = str(exc)
                group.append((uid, compiled))
            verdict, detail = trial(source, sample, group, domain == 'real', full=True)
            return verdict, detail, source['omitted_selectors']
    except TimeBudget:
        return 'replay unavailable', 'four-second replay budget exhausted', lead.get('selectors', [])
    except NUMERICAL as exc:
        return 'replay unavailable', str(exc), lead.get('selectors', [])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('export', 'leads', 'condition_reviews', 'output'):
        p.add_argument(name, type=Path)
    p.add_argument('--layout', type=Path)
    p.add_argument('--overlay', type=Path)
    a = p.parse_args()
    families, _, records = inventory(a.export, a.overlay, a.layout)
    families = {g.name: g for g in families}
    by_locator, _ = vendor_families()
    with a.condition_reviews.open(newline='') as f:
        work = condition_families(by_locator, csv.DictReader(f, delimiter='\t'))
    counts, printed = Counter(), Printed()
    with a.leads.open() as source, a.output.open('w') as dest:
        for lead in map(json.loads, source):
            key = (lead['rule'], lead['domain'])
            verdict, detail, selectors = replay(lead, printed, families[key[0]], records)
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
