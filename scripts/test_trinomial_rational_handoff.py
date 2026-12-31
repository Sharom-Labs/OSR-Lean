"""Replay the released square-substitution prefix for work problem 38659."""
import csv
import re
import unittest
from pathlib import Path

from check_rubi_extension import term
from rubi_extension_match import eval_term, freeze, match

ROOT = Path(__file__).resolve().parents[1]


def square_substitution(source):
    """First match among the released §1.2.2.4 square/extraction candidates."""
    with (ROOT / 'data/rubi-release-rules.tsv').open(newline='') as file:
        rows = csv.DictReader(file, delimiter='\t')
        for row in rows:
            number = int(row['rule'])
            if '/1.2.2.4 ' not in row['section'] or not 3 <= number <= 10:
                continue
            # The release table uses m. for Optional[Pattern[m, Blank[]]].
            pattern = re.sub(r'\b(\w+)\.', r'\1_.', row['pattern'])
            pattern, n = re.subn(r', x_symbol\]$', ', x]', pattern)
            assert n == 1
            _, body, binder = freeze(term(pattern))
            assert binder == 'x'
            guards = freeze(term(row['conditions']))
            assert guards[0] == 'List'
            for env in match(body, source, {'x': 'x'}):
                good = eval_term(('And', *guards[1:]), env)
                if not isinstance(good, bool):
                    raise ValueError(f'unsupported release guard in rule {number}')
                if good:
                    return number, eval_term(freeze(term(row['result'])), env)
    return None


class RationalHandoff(unittest.TestCase):
    def test_work_38659_keeps_the_released_square_substitution(self):
        source = freeze(term('(A+B*x^2)/(x^3*(a+b*x^2+c*x^4)^2)'))
        for b, rule in (('b', 9), (0, 10)):
            with self.subTest(b=b):
                env = {'b': b}
                expected = eval_term(freeze(term(
                    'Subst[Int[(A+B*x)/(x^2*(a+b*x+c*x^2)^2),x],x,x^2]/2')), env)
                self.assertEqual(square_substitution(eval_term(source, env)), (rule, expected))

    def test_neighboring_released_inputs_keep_their_square_prefix(self):
        # The inputs occur consecutively in the solved partition. Replay the
        # selected release result, not their stored antiderivatives.
        for problem, weight, residual_order, rule in (
            (38654, 7, 3, 9), (38655, 5, 2, 9), (38656, 3, 1, 9),
            (38657, 1, 0, 7), (38658, -1, -1, 9),
        ):
            with self.subTest(problem=problem):
                source = eval_term(freeze(term(f'x^({weight})*(A+B*x^2)/(a+b*x^2+c*x^4)^2')), {})
                expected = eval_term(freeze(term(
                    f'Subst[Int[x^({residual_order})*(A+B*x)/(a+b*x+c*x^2)^2,x],x,x^2]/2')), {})
                self.assertEqual(square_substitution(source), (rule, expected))


if __name__ == '__main__':
    unittest.main()
