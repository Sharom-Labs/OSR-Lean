#!/usr/bin/env python3
"""Cross-check written-form coverage leads against the vendored formula."""
import argparse
import csv
import json
from pathlib import Path

import mpmath as mp

from check_ranges import TimeBudget, time_budget
from check_rule_coverage import Audit, NUMERICAL, union
from range_sampling import Sample
from rule_coverage_inventory import inventory
from rule_coverage_printed import Printed, replay


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('export', type=Path)
    p.add_argument('scan', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('--overlay', type=Path)
    p.add_argument('--chapter', action='append')
    a = p.parse_args()
    _, _, records = inventory(a.export, a.overlay)
    audit = Audit(records)
    printed = Printed()
    with a.output.open('w', newline='') as f, a.scan.open() as scan:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        w.writerow(['original rule', 'domain', 'id', 'verdict', 'reason', 'sample'])
        for line in scan:
            g = json.loads(line)
            if a.chapter and not any(g['section'] == s or g['section'].startswith(s + '.') for s in a.chapter):
                continue
            n = sum(len(d['candidates']) for d in g['domains'].values())
            if not n:
                continue
            for dom, d in g['domains'].items():
                group = [(u, audit.compile(u)) for u in d['proved']]
                for lead in d['candidates']:
                    uid = lead['id']
                    s = Sample.from_dict(lead['sample'])
                    real = dom == 'real'
                    try:
                        with time_budget(5 / n), mp.workdps(300):
                            source = audit.statement(uid, bool(lead['audit_rows']))
                            origin = printed.statement(records[uid]['legacy_id'])
                            k, detail, ps = replay(origin, source, s, real)
                            if k == 'printed match':
                                env, t = ps.at_precision(origin, real)
                                cover, info = union(group, (origin['x'], origin['body']), env, ps.functions, real, t)
                                if cover != 'outside':
                                    k, detail = 'not comparable' if cover == 'unknown' else 'covered', info
                            s = ps
                    except (*NUMERICAL, TimeBudget) as exc:
                        k, detail = 'not comparable', str(exc) or 'printed replay budget exhausted'
                    w.writerow([g['family'], dom, uid, k, json.dumps(detail, separators=(',', ':')), json.dumps(s.serialise())])
                f.flush()


if __name__ == '__main__':
    main()
