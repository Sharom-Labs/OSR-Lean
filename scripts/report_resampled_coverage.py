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
NUMERICAL_LEAD = 'numerical lead outside'
EMPTY_REAL = 'no admissible real parameters'
COUNT = re.compile(r'(\d+) sample\(s\) covered by at least one proved variant')


def baseline_count(row):
    found = COUNT.search(row['reason'])
    return int(found[1]) if found else 0


def blockers(result):
    if not result:
        return 'Condition-directed pass not recorded for this row.'
    observed = ', '.join(f'{k}: {n}' for k, n in sorted(result['observed'].items())) or 'no trials completed'
    common = sorted(((k, n) for k, n in result['blocked'].items() if k), key=lambda p: (-p[1], p[0]))[:3]
    detail = '; '.join(f'{message} ({n})' for message, n in common)
    trail = ', '.join(f'{phase}: {status} (cursor {start}–{end})'
                      for phase, status, start, end in result['passes'])
    return f'{observed}; {trail}' + (f'; {detail}' if detail else '')


def lead_key(lead):
    fields = ('rule', 'domain', 'source')
    sample = lead.get('sample') or json.loads(lead['evidence'])
    return (*[lead[k] for k in fields], json.dumps(sample, sort_keys=True, separators=(',', ':')))


def candidates(row, result):
    base = dict(rule=row['original rule'], domain=row['domain'], section=row['section'])
    if row['witness'] and row['verdict'] == UNKNOWN:
        yield dict(base, source='prior audit', evidence=row['witness'])
    for lead in result['leads'] if result else ():
        qualification = 'Rubi may not use the rule here' if lead.get('selectors') else ''
        yield dict(base, source='directed scan', qualification=qualification, **lead)


def replay_reason(review):
    verdict = review.get('replay_120')
    if verdict is None:
        return '120-digit replay not recorded'
    detail = review['replay_detail']
    if verdict == 'outside' and isinstance(detail, dict):
        checks = []
        for variant, failures in detail.get('failed_exported_tests', {}).items():
            if failures:
                diagnostic = json.dumps(failures[0], separators=(',', ':'))
                checks.append(f'{variant}: {diagnostic}')
        if checks:
            return '120-digit replay outside the certified union; failing export tests: ' + '; '.join(checks)
    return f'120-digit replay: {verdict}; {detail}'


def evaluated_outside(review):
    """Require a reproducible exclusion for every certified variant, not merely a failed match."""
    detail = review.get('replay_detail')
    if review.get('replay_120') != 'outside' or not isinstance(detail, dict):
        return False
    failed = detail.get('failed_exported_tests', {})
    return bool(failed) and set(detail.get('excluded', ())) == failed.keys() and all(
        guards and all(isinstance(g, dict) and g.get('false guard') for g in guards)
        for guards in failed.values())


def revised(row, result, reviews=None):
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
    open_leads, replay_reasons, covered, rejected = [], [], set(), []
    evaluated = 0
    for lead in candidates(row, result):
        review = (reviews or {}).get(lead_key(lead), {})
        if review.get('replay_120') == 'covered':
            covered.add(review['replay_detail'])
        elif review.get('replay_120') == 'rejected lead':
            rejected.append(review['replay_detail'])
        else:
            open_leads.append(lead)
            replay_reasons.append(replay_reason(review))
            evaluated += evaluated_outside(review)
    if rejected and result:
        # The scan deduplicates outside samples by their exclusion tests.
        # A rejected representative does not justify counting other samples
        # with that signature. Keep covered trials and validated witnesses.
        new = min(new, result['covered'] + evaluated)
        row['comparable samples'] = max(old, new)
    if open_leads:
        first = open_leads[0]
        witness = first.get('evidence') or json.dumps(first['sample'], separators=(',', ':'))
        verified = evaluated == len(open_leads)
        row.update(verdict=NUMERICAL_LEAD if verified else UNKNOWN, witness=witness,
                   reason=(f'{evaluated} numerical lead(s) outside the certified union; not a proof of a gap. '
                           if verified else f'{len(open_leads) - evaluated} candidate(s) lack a comparable replay. ')
                          + f'{why}. ' + ' | '.join(dict.fromkeys(replay_reasons)))
        if any(a.get('qualification') for a in open_leads):
            row['reason'] += ' Rubi may not use the rule at a candidate with an omitted selector.'
    elif row['comparable samples'] or covered:
        previous_reason = row['reason']
        row.update(verdict=NOT_FOUND, witness='')
        row['comparable samples'] = max(row['comparable samples'], int(bool(covered)))
        row['reason'] = (f'Finite numerical search, not a proof. Directed scan: {why}. '
                         f'Previous pool: {old} comparable; directed pool: {new} comparable.')
        if result is None and previous_reason:
            row['reason'] += f' Previous audit: {previous_reason}'
        if covered:
            row['reason'] += ' The replayed candidates are covered by: ' + ', '.join(sorted(covered)) + '.'
            row['proved variants'] = ', '.join(dict.fromkeys(filter(None, [row['proved variants'], *sorted(covered)])))
    elif result and result['status'] == 'empty real chart':
        row.update(verdict=EMPTY_REAL, reason=json.dumps(result['empty_certificate'], separators=(',', ':')))
    elif result:
        row.update(verdict=UNKNOWN, reason=f'{why}. Previous audit: {row["reason"]}')
    if rejected:
        points = ', '.join(str(r['x']) for r in rejected)
        row['reason'] += (f' Discarded {len(rejected)} candidate(s): directional derivative checks on the '
                          f'written chart fail at 120 digits at x = {points}.')

    if row['verdict'] == NOT_FOUND and row['comparable samples'] < 20:
        row['reason'] += (f' Fewer than 20 comparable samples ({row["comparable samples"]}); '
                          f'directed pass evidence: {why}.')
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('previous', type=Path)
    p.add_argument('output_directory', type=Path)
    p.add_argument('stores', type=Path, nargs='+')
    p.add_argument('--reviews', type=Path, help='120-digit replay against the updated certified union')
    a = p.parse_args()
    reviews = {}
    if a.reviews is not None:
        with a.reviews.open() as f:
            reviews = {lead_key(r): r for r in map(json.loads, f)}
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
            row = revised(baseline, result, reviews)
            writer.writerow(row)
            verdicts[d, row['verdict']] += 1
            if row['comparable samples'] >= 20:
                reached[d] += 1
                reached_families.setdefault(k, set()).add(d)
            for lead in candidates(baseline, result):
                leads.write(json.dumps(lead) + '\n')
            if result:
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
