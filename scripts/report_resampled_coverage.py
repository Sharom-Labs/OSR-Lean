#!/usr/bin/env python3
"""Publish comparable-sample counts and the replay queue from coverage stores."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re
import sqlite3


ORIGINAL = 'covered by the original'
NOT_FOUND = 'nothing found outside'
UNKNOWN = 'cant be evaluated'
COUNT = re.compile(r'(\d+) sample\(s\) covered by at least one proved variant')


def baseline_count(row):
    found = COUNT.search(row['reason'])
    return int(found[1]) if found else 0


def blockers(result):
    if not result:
        return 'Condition-directed pass not recorded for this row.'
    observed = ', '.join(f'{k}: {n}' for k, n in sorted(result['observed'].items())) or 'no trials completed'
    common = sorted(result['blocked'].items(), key=lambda p: (-p[1], p[0]))[:3]
    detail = '; '.join(f'{message} ({n})' for message, n in common)
    trail = ', '.join(f'{phase}: {status} (cursor {start}–{end})'
                      for phase, status, start, end in result['passes'])
    return f'{observed}; {trail}' + (f'; {detail}' if detail else '')


def revised(row, result):
    row = dict(row)
    old = baseline_count(row)
    new = result['comparable'] if result else 0
    # No stable keys for the old sample pool: do not add counts if pools might overlap.
    row['comparable samples'] = max(old, new)
    if row['verdict'] in (ORIGINAL, 'gap'):
        return row
    if result and result['status'] == 'original':
        row.update(verdict=ORIGINAL, witness='', reason='Certified original: ' + result['original'])
        return row
    why = blockers(result)
    if result and result['leads']:
        row.update(verdict=UNKNOWN, witness=json.dumps(result['leads'][0]['sample'], separators=(',', ':')),
                   reason=f"{len(result['leads'])} candidate(s) outside the certified union replayed at 120 digits; "
                          f'analytic disposition required. {why}')
        if any(a.get('selectors') for a in result['leads']):
            row['reason'] += ' Rubi may not use this rule at a candidate with an omitted selector.'
    elif row['witness'] and row['verdict'] == UNKNOWN:
        row['reason'] += f'; prior witness still needs a disposition. Directed scan: {why}'
    elif row['comparable samples']:
        row['verdict'] = NOT_FOUND
        row['reason'] = (f'Finite numerical search, not a proof. Directed scan: {why}. '
                         f'Previous pool: {old} comparable; directed pool: {new} comparable.')
        if row['comparable samples'] < 20:
            row['reason'] += ' Fewer than 20 comparable samples; see the pass limits and outcomes above.'
    elif result:
        row.update(verdict=UNKNOWN, reason=f'{why}. Previous audit: {row["reason"]}')
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('previous', type=Path)
    p.add_argument('output_directory', type=Path)
    p.add_argument('stores', type=Path, nargs='+')
    a = p.parse_args()
    results = {}
    for path in a.stores:
        with sqlite3.connect(path.resolve().as_uri() + '?mode=ro', uri=True) as db:
            for k, d, raw in db.execute('SELECT family, domain, evidence FROM coverage'):
                if (k, d) in results:
                    raise ValueError(f'overlapping stores: {k} ({d})')
                results[k, d] = json.loads(raw)
    a.output_directory.mkdir(parents=True, exist_ok=True)
    verdicts, reached = Counter(), Counter()
    reached_families = {}
    with (a.previous.open(newline='') as src,
          (a.output_directory / 'coverage-by-rule.tsv').open('w', newline='') as target,
          (a.output_directory / 'coverage-leads.jsonl').open('w') as leads):
        reader = csv.DictReader(src, delimiter='\t')
        fields = list(reader.fieldnames)
        fields.insert(fields.index('verdict'), 'comparable samples')
        writer = csv.DictWriter(target, fields, delimiter='\t', lineterminator='\n')
        writer.writeheader()
        emitted = set()
        for baseline in reader:
            k, d = baseline['original rule'], baseline['domain']
            result = results.get((k, d))
            row = revised(baseline, result)
            writer.writerow(row)
            verdicts[d, row['verdict']] += 1
            if row['comparable samples'] >= 20:
                reached[d] += 1
                reached_families.setdefault(k, set()).add(d)
            if baseline['witness'] and baseline['verdict'] == UNKNOWN:
                leads.write(json.dumps(dict(rule=k, domain=d, section=baseline['section'],
                                            source='prior audit', evidence=baseline['witness'])) + '\n')
            if result:
                for lead in result['leads']:
                    qualification = ('Rubi may not use this rule at this sample' if lead.get('selectors') else '')
                    leads.write(json.dumps(dict(rule=k, domain=d, section=baseline['section'],
                                                source='directed scan', qualification=qualification, **lead)) + '\n')
                emitted.add((k, d))
        if results.keys() - emitted:
            raise ValueError(f'store contains {len(results.keys() - emitted)} rows not found in the baseline')
    print(f'{len(reached_families)} distinct Rubi rules with at least 20 comparable samples in a domain '
          f'({sum(len(ds) == 2 for ds in reached_families.values())} in both)')
    for d in ('real', 'complex'):
        print(f'{d}: {reached[d]} rows with at least 20 comparable samples; ' +
              ', '.join(f'{n} {v}' for (dom, v), n in sorted(verdicts.items()) if dom == d))


if __name__ == '__main__':
    main()
