#!/usr/bin/env python3
"""Assemble per-rule verdicts without promoting numerical leads to confirmed gaps."""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path

from rule_coverage_inventory import vendor_families
from rule_names import DOMAINS


VERDICTS = ('covered by the original', 'nothing found outside', 'gap', 'cant be evaluated')


def encoded(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(',', ':'))


def read_tsv(file):
    with file.open(newline='') as f:
        yield from csv.DictReader(f, delimiter='\t')


def write_tsv(file, header, rows):
    tmp = file.with_suffix('.tmp')
    with tmp.open('w', newline='') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(header)
        w.writerows(rows)
    tmp.replace(file)


def classify(d, checked, receipt):
    if d['original']:
        return VERDICTS[0], '', f"Certified original: {d['original']}"
    if receipt is not None:
        return VERDICTS[2], receipt['witness'], receipt['reason']
    findings = Counter(r['verdict'] for r in checked)
    if findings['printed match']:
        return VERDICTS[3], next(r['sample'] for r in checked if r['verdict'] == 'printed match'), (
            f"{findings['printed match']} printed-form numerical lead(s) require analytic confirmation")
    if len(checked) < len(d['candidates']):
        return VERDICTS[3], '', 'Unreviewed written-form numerical leads'
    counts = Counter(d['counts'])
    missing = Counter(d['unsupported'])
    missing.update(r['reason'] for r in checked if r['verdict'] == 'not comparable')
    if counts['covered'] or findings and not findings['not comparable']:
        return VERDICTS[1], '', ('Finite numerical search only; '
                                  f"{counts['covered']} sample(s) covered by at least one proved variant; "
                                  f"{len(checked)} printed-form comparisons; {sum(missing.values())} unsupported checks")
    return VERDICTS[3], '', ('; '.join(f'{k} ({n})' for k, n in missing.most_common(5)) or
                              ('No migrated statement' if not counts else 'No comparable local sample'))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('shards', type=Path, nargs='+')
    p.add_argument('--printed', nargs='*', type=Path, default=[])
    p.add_argument('--delta', nargs='*', type=Path, default=[])
    p.add_argument('--printed-delta', nargs='*', type=Path, default=[])
    p.add_argument('--receipts', type=Path)
    a = p.parse_args()
    rows, checked, receipts = {}, defaultdict(list), {}
    for f in a.shards:
        for line in f.read_text().splitlines():
            g = json.loads(line)
            if g['family'] in rows:
                p.error(f'duplicate scanned family {g["family"]}')
            rows[g['family']] = g
    updated = set()
    for f in a.delta:
        for line in f.read_text().splitlines():
            g = json.loads(line)
            if g['family'] not in rows or g['family'] in updated:
                p.error(f'invalid delta family {g["family"]}')
            updated.add(g['family'])
            rows[g['family']] = g
    for f in a.printed:
        for r in read_tsv(f):
            if r['original rule'] not in updated:
                checked[r['original rule'], r['domain']].append(r)
    for f in a.printed_delta:
        for r in read_tsv(f):
            if r['original rule'] not in updated:
                p.error(f'printed delta without matching scan: {r["original rule"]}')
            checked[r['original rule'], r['domain']].append(r)
    if a.receipts:
        for r in read_tsv(a.receipts):
            k = r['original rule'], r['domain']
            if k in receipts or not r['witness'] or not r['reason']:
                p.error(f'invalid gap receipt for {k}')
            receipts[k] = r
    _, families = vendor_families()
    if rows.keys() != {f.name for f in families}:
        p.error(f'missing scan data for {len({f.name for f in families} - rows.keys())} families')
    counts = defaultdict(Counter)
    unavailable = Counter()
    report, replay_rows = [], []
    for f in families:
        g = rows[f.name]
        for domain in DOMAINS:
            d = g['domains'][domain]
            key = f.name, domain
            matches = checked[key]
            verdict, witness, reason = classify(d, matches, receipts.get(key))
            counts[f.section][verdict] += 1
            if verdict == VERDICTS[3]:
                why = set(d['unsupported']) | {r['reason'] for r in matches if r['verdict'] == 'not comparable'}
                unavailable.update(why or {reason})
            report.append([*key, ';'.join(d['proved']), verdict, witness, reason, f.section, encoded(g['locators'])])
            for lines, result, detail in d['replays']:
                replay_rows.append([*key, ','.join(map(str, lines)), result, encoded(detail)])
    a.output.mkdir(parents=True, exist_ok=True)
    write_tsv(a.output / 'coverage-by-rule.tsv', ['original rule', 'domain', 'proved variants', 'verdict', 'witness',
                                                  'reason', 'section', 'copies'], report)
    write_tsv(a.output / 'coverage-by-section.tsv', ['section', *VERDICTS],
              [[s, *(c[v] for v in VERDICTS)] for s, c in counts.items()])
    write_tsv(a.output / 'coverage-unavailable.tsv', ['unavailable function or reason', 'rule/domain pairs'],
              unavailable.most_common())
    write_tsv(a.output / 'coverage-outside-replay.tsv', ['original rule', 'domain', 'audit rows', 'result', 'evidence'],
              replay_rows)
    print(dict(sum(counts.values(), Counter())), 'rule/domain pairs;', len(replay_rows), 'distinct outside replays')


if __name__ == '__main__':
    main()
