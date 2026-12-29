"""Replay inside suspicions without equating an evaluator discrepancy to a Lean failure."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import csv
import json
import re

import mpmath as mp

from check_ranges import TimeBudget, time_budget
from range_sampling import Sample, local, state
from range_statements import Statements, Unsupported
from rule_coverage_inventory import certified


def proofs(directory, overlay=None):
    found = defaultdict(set)
    for path in filter(None, (directory, overlay)):
        for file, member in [('integration.osr.json', 'rules'), ('integration.fractional_powers.json', 'records')]:
            for r in json.loads((path / file).read_bytes())[member]:
                found[r['id']].update(certified(r['verification']))
    return found


def replay(stmt, sample, domain):
    with mp.workdps(300):
        try:
            if excluded := state(stmt, sample, domain == 'real'):
                return 'excluded', 'Condition or point guard fails: ' + ', '.join(map(str, sorted(excluded)))
            status, detail = local(stmt, sample, domain == 'real', check_continuity=True)
            return status, json.dumps(detail, separators=(',', ':')) if detail is not None else ''
        except Unsupported as exc:
            return 'not comparable', str(exc)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('review', type=Path)
    p.add_argument('export', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('--overlay', type=Path)
    a = p.parse_args()
    st = Statements()
    found = proofs(a.export, a.overlay)
    groups = defaultdict(lambda: defaultdict(list))
    with a.review.open(newline='') as f:
        for i, r in enumerate(csv.DictReader(f, delimiter='\t'), 2):
            if 'SUSPECT inside failure' in r['reason']:
                groups[r['id']][r['domain'], r['witness point']].append(i)
    counts = Counter()
    with a.output.open('w', newline='') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n'); w.writerow(
            ['audit rows', 'id', 'domain', 'proved', 'replay', 'evidence', 'witness'])
        for uid, samples in groups.items():
            for ((domain, witness), lines) in samples.items():
                # Divide the five seconds of this rule among its distinct samples.
                try:
                    with time_budget(5 / len(samples)):
                        status, detail = replay(st.rule(uid), Sample.from_dict(json.loads(witness)), domain)
                except (Unsupported, TimeBudget, ValueError, IndexError, KeyError, ZeroDivisionError) as exc:
                    status, detail = 'not comparable', str(exc) or 'five-second rule budget'
                proved = domain in found.get(uid, ())
                w.writerow([','.join(map(str, lines)), uid, domain, proved, status, detail, witness]); f.flush()
                counts[proved, status] += len(lines)
    print(counts)


if __name__ == '__main__':
    main()
