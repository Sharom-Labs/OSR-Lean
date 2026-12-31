"""Regression cases from the A/C condition cross-checks, plus temporary mutations."""
import csv

import json
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import time
import unittest

import mpmath as mp

from check_ranges import rule_report, time_budget
from range_conditions import holds
from range_review import Row, dict_rows, exact_by_definedness, inventory
from range_sampling import Sample, Scan, local, probe, scan, state
from range_statements import ROOT, Statements, Unsupported
from range_values import Function, NoValue, near, value


CASES = json.loads((ROOT / 'scripts/test_data/range_review_cases.json').read_text(encoding='utf-8'))


class TestRanges(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.st = Statements()
        cls.inventory = inventory(ROOT / 'data/condition-ranges.tsv')

    def check_receipt(self, receipt, expected):
        # This optional check verifies the provenance against the maintainer's files.
        if folder := os.environ.get('OSR_RANGE_REVIEW'):
            file, line = receipt.split(':')
            raw = list(dict_rows(Path(folder) / file))[int(line) - 2]
            self.assertEqual(expected, raw['verdict'])

    def test_reviewed_necessary_guards(self):
        self.assertEqual(len(CASES['exact']), 20)
        for uid, domain, index, receipt, _ in CASES['exact']:
            with self.subTest(receipt=receipt, id=uid, domain=domain):
                self.check_receipt(receipt, 'exact')
                d = self.st.rule(uid)
                g, real = frozenset([index]), domain == 'real'
                self.assertTrue(exact_by_definedness(d, g, real))
                with time_budget(5):
                    result = scan(d, real, {g}, 130, 120, time.process_time() + 2)
                self.assertGreater(result.counts['inside matches'], 0, result.reason())
                self.assertIsNone(result.inside_failure)
                self.assertNotIn(g, result.outside)

    def test_reviewed_outside_witnesses(self):
        self.assertEqual(len(CASES['too strict']), 20)
        for uid, domain, index, receipt, _, sample in CASES['too strict']:
            with self.subTest(receipt=receipt, id=uid, domain=domain):
                self.check_receipt(receipt, 'too strict')
                d = self.st.rule(uid)
                g, real = frozenset([index]), domain == 'real'
                result = Scan()
                with time_budget(5):
                    probe(d, Sample.from_dict(sample), real, 150, {g}, result)
                self.assertIn(g, result.outside, result.reason())
                self.assertIsNone(result.inside_failure)

    def test_five_wrong_temporary_copies(self):
        seen = set()
        for uid, domain, _, _, _ in CASES['exact']:
            if uid in seen:
                continue
            seen.add(uid)
            with self.subTest(id=uid), TemporaryDirectory() as directory:
                root = Path(directory)
                (root / 'data').mkdir()
                with (root / 'data/layout-v2.tsv').open('w', newline='', encoding='utf-8') as f:
                    csv.writer(f, delimiter='\t').writerow(self.st.layout[uid])
                source, _ = self.st.source(uid)
                dest = root / source.relative_to(ROOT)
                dest.parent.mkdir(parents=True)
                text = source.read_text(encoding='utf-8')
                name = self.st.layout[uid][4].rsplit('.', 1)[-1]
                # Add x to exactly the declaration being copied. Its derivative now differs by 1.
                pat = re.compile(rf'(\bdef {re.escape(name)}\s*:\s*CalculusRule\b.*?^  result := )([^\n]+)', re.S | re.M)
                text, n = pat.subn(lambda m: m[1] + '(.app2 .add ' + m[2] + ' (.var "x"))', text, count=1)
                self.assertEqual(n, 1)
                dest.write_text(text, encoding='utf-8')
                copied = Statements(root)
                result = list(rule_report(copied, uid, self.inventory[uid], {}, 120, 130, 5, (domain,)))
                failures = [r for r in result if 'SUSPECT inside failure' in r[-1]]
                self.assertTrue(failures, result)
                self.assertTrue(all(r[3] == 'not examined' for r in failures))
            if len(seen) == 5:
                break
        self.assertEqual(len(seen), 5)

    def test_unsupported_guard_is_not_success(self):
        uid = CASES['exact'][0][0]
        row = Row(uid, 'written', 'unknown syntax from a note only', 'sufficient', '-', '')
        result, = rule_report(self.st, uid, [row], {}, 120, 2, 5, ('real',))
        self.assertEqual(result[3], 'not examined')
        self.assertIn('necessity not established', result[-1])

    def test_off_cut_complex_spelling_matches_written_guard(self):
        uid = 'integration.rubi04_03_07Rule017CotPowerTimesPowerOfBinomialInTanRewritingAtStationaryReciprocalScale'
        d = self.st.rule(uid)
        label = 'Or[IntegerQ[Add[m, Multiply[-1, Multiply[n, p]]]], OffCutComplex[Multiply[d, Cot[e]]]]'
        row = Row(uid, 'written', label, '-', 'sufficient', '')
        indices = row.group(d, False)
        self.assertEqual(len(indices), 1)
        guard = d['conditions'][next(iter(indices))]
        self.assertTrue(holds(guard, {'m': 2, 'n': 1, 'p': 1, 'd': -1, 'e': mp.mpf('0.5')}, False, {}))
        self.assertFalse(holds(guard, {'m': mp.mpf('1.5'), 'n': 1, 'p': 1, 'd': -1, 'e': mp.mpf('0.5')}, False, {}))

    def test_registered_predicates_on_concrete_functions(self):
        expr = ('var', 'x')
        sq = ('pow', expr, ('int', 2))
        fn = ('fn', 'u', [expr])
        fs = {'u': Function('x', sq)}

        def c(name, *body):
            return ('pred', 'osr1#' + name, 'x', body, [])

        self.assertTrue(holds(c('open_domain', fn), {}, True, fs))
        self.assertTrue(holds(c('defined_near', fn, sq), {}, True, fs))
        self.assertTrue(holds(c('nonconstant', fn), {}, True, fs))
        self.assertFalse(holds(c('nonconstant', fn), {}, True, {'u': 1}))
        self.assertTrue(holds(c('rewrites', fn, sq), {}, True, fs))
        self.assertFalse(holds(c('rewrites', fn, expr), {}, True, fs))
        self.assertTrue(holds(('offCutComplex', ('int', -1)), {}, True, fs))
        self.assertFalse(holds(('offCutComplex', ('int', -1)), {}, False, fs))
        sqrt = ('app2', 'root', expr, ('int', 2))
        self.assertFalse(holds(c('open_domain', sqrt), {}, True, fs))
        self.assertFalse(holds(c('defined_near', sqrt, sq), {}, True, fs))
        with self.assertRaises(Unsupported):
            holds(c('defined_near', sqrt, ('app1', 'sin', expr)), {}, True, fs)

    def test_differentiation_does_not_report_cancellation_as_a_failure(self):
        uid = 'integration.rubi06_01_12Rule046XPowerTimesPowerOfCoshOfBinomialReductionDenominatorConditions'
        d = self.st.rule(uid)
        center = {'a': '0', 'b': '3', 'm': '2', 'n': '3/2', 'p': '3'}
        with mp.workdps(300), time_budget(5):
            self.assertEqual(local(d, Sample(center, {}, '4.4', {'I1': '2'}), True)[0], 'matches')
        center = {'a': '1', 'b': '2', 'm': '-5', 'n': '-2', 'p': '2'}
        with mp.workdps(120), time_budget(5):
            with self.assertRaisesRegex(Unsupported, 'cancellation exceeds'):
                local(d, Sample(center, {}, '0.019', {'I1': '1'}), False)

    def test_bessel_j_integer_order_can_cross_the_negative_axis(self):
        bessel = lambda n, z: ('head', 'rubi1#BesselJ', (n, ('int', z)))
        one = ('int', 1)
        for real in (True, False):
            self.assertTrue(near(value(bessel(one, -2), {}, real), -value(bessel(one, 2), {}, real)))
            half = ('app2', 'div', one, ('int', 2))
            with self.assertRaises(NoValue):
                value(bessel(half, -2), {}, real)

    def test_atan2_and_polygamma_follow_exported_domains(self):
        atan2 = ('head', 'rubi1#Atan2', (('int', -1), ('int', 0)))
        self.assertTrue(near(value(atan2, {}, True), mp.pi))
        with self.assertRaises(NoValue):
            value(atan2, {}, False)
        gamma = ('head', 'rubi1#PolyGamma', (('int', 0), ('int', 1)))
        self.assertTrue(near(value(gamma, {}, False), -mp.euler))

    def test_principal_branches(self):
        expr = ('var', 'z')
        z = mp.mpc(-1, 0)
        self.assertTrue(near(value(('app1', 'ln', expr), {'z': z}, False), mp.pi * mp.j))
        with self.assertRaises(NoValue):
            value(('app2', 'root', expr, ('int', 2)), {'z': z}, False, varying={'z'})
        self.assertTrue(near(value(('app2', 'root', expr, ('int', 2)), {'z': z}, False), mp.j))
        z = 2 * mp.j
        with self.assertRaises(NoValue):
            value(('app1', 'arctan', expr), {'z': z}, False, varying={'z'})
        with mp.workdps(45):
            phi = mp.mpf('1.2')
            n, m = mp.mpf('1.7'), mp.mpf('0.3')
            got = value(('head', 'rubi1#EllipticPi', [('var', p) for p in 'npm']), dict(zip('npm',(n,phi,m))), True)
            self.assertTrue(near(got, mp.re(mp.ellippi(n, phi, m))))


if __name__ == '__main__':
    unittest.main()
