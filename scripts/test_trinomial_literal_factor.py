"""Check the literal biquadratic fallback without replaying released Rubi."""
from collections import Counter
from math import isqrt
import unittest

from check_rubi_extension import read_rules, term
from rubi_extension_match import Downvalues, eval_term, freeze


class LiteralBiquadraticFactor(unittest.TestCase):
    def test_symbolic_binomial_order_without_quadratic_quartic_term(self):
        key = 'integration.rubiExtension01_02_02_03FactorIntegerReal'
        rule = next(r for r in read_rules() if r.id == key)
        utilities = {'GeQ': lambda a, b: a >= b, 'Sqrt': isqrt}
        for n in (2, 3):
            with self.subTest(p=-n):
                source = eval_term(freeze(term(f'(1+x^2)^q*(1-x^4)^(-{n})')), {})
                trace = Counter()
                actual = Downvalues([rule], trace, utilities=utilities).solve(
                    source, lambda b: ('Residual', b))
                expected = eval_term(freeze(term(
                    f'(-4)^{n}*Residual[(1+x^2)^q*(2-2*x^2)^(-{n})*(-2-2*x^2)^(-{n})]')), {})
                self.assertEqual(actual, expected)
                self.assertEqual(trace, {key: 1})

    def test_weighted_biquadratic_emits_three_ordinary_powers(self):
        key = 'integration.rubiExtension01_02_02_04FactorIntegerEven'
        rule = next(r for r in read_rules() if r.id == key)
        utilities = {'GeQ': lambda a, b: a >= b, 'Sqrt': isqrt}
        for m, q in (('10', '(-1/2)'), ('m', 'q')):
            with self.subTest(m=m, q=q):
                carrier = f'x^{m}*(1+x^2)^{q}'
                source = eval_term(freeze(term(f'{carrier}*(1-x^4)^(-2)')), {})
                expected = eval_term(freeze(term(
                    f'16*Residual[{carrier}*(2-2*x^2)^(-2)*(-2-2*x^2)^(-2)]')), {})
                trace = Counter()
                actual = Downvalues([rule], trace, utilities=utilities).solve(source, lambda b: ('Residual', b))
                self.assertEqual(actual, expected)
                self.assertEqual(trace, {key: 1})

    def test_negative_leading_biquadratic_chooses_signed_factors(self):
        for section, weight in (('03', '1'), ('04', 'x^(-2)')):
            with self.subTest(section=section):
                key = f'integration.rubiExtension01_02_02_{section}FactorNegativeEvenReal'
                rule = next(r for r in read_rules() if r.id == key)
                utilities = {'GeQ': lambda a, b: a >= b, 'GtQ': lambda a, b: a > b, 'Sqrt': isqrt}
                carrier = f'{weight}*(1+2*x^2)^(1/2)'
                source = eval_term(freeze(term(f'{carrier}*(1-x^4)^(-1/2)')), {})
                expected = eval_term(freeze(term(
                    f'4^(1/2)*Residual[{carrier}*(2-2*x^2)^(-1/2)*(2+2*x^2)^(-1/2)]')), {})
                trace = Counter()
                actual = Downvalues([rule], trace, utilities=utilities).solve(source, lambda b: ('Residual', b))
                self.assertEqual(actual, expected)
                self.assertEqual(trace, {key: 1})

    def test_positive_leading_biquadratic_exposes_both_literal_factors(self):
        for section, weight in (('03', '1'), ('04', 'x^(-2)')):
            with self.subTest(section=section):
                key = f'integration.rubiExtension01_02_02_{section}FactorPositiveEvenReal'
                rule = next(r for r in read_rules() if r.id == key)
                utilities = {'GeQ': lambda a, b: a >= b, 'GtQ': lambda a, b: a > b, 'Sqrt': isqrt}
                carrier = f'{weight}*(1+2*x^2)^(1/2)'
                source = eval_term(freeze(term(f'{carrier}*(-1+x^4)^(-1/2)')), {})
                expected = eval_term(freeze(term(
                    f'4^(1/2)*Residual[{carrier}*(2*x^2+2)^(-1/2)*(2*x^2-2)^(-1/2)]')), {})
                trace = Counter()
                actual = Downvalues([rule], trace, utilities=utilities).solve(source, lambda b: ('Residual', b))
                self.assertEqual(actual, expected)
                self.assertEqual(trace, {key: 1})

    def test_unweighted_quartic_with_middle_term_emits_ordinary_signed_factors(self):
        rules = {r.id: r for r in read_rules()}
        for sign, quartic, factors in (
            ('Positive', '2+3*x^2+x^4', '(4+2*x^2)^(-1/2)*(2+2*x^2)^(-1/2)'),
            ('Negative', '2-x^2-x^4', '(2-2*x^2)^(-1/2)*(4+2*x^2)^(-1/2)'),
        ):
            with self.subTest(sign=sign):
                key = f'integration.rubiExtension01_02_02_03Factor{sign}Real'
                source = eval_term(freeze(term(f'(1+2*x^2)^q*({quartic})^(-1/2)')), {})
                trace = Counter()
                utilities = {'GeQ': lambda a, b: a >= b, 'GtQ': lambda a, b: a > b, 'Sqrt': lambda a: isqrt(a.numerator)}
                result = Downvalues([rules[key]], trace, utilities=utilities).solve(source, lambda b: ('Residual', b))
                expected = eval_term(freeze(term(f'4^(1/2)*Residual[(1+2*x^2)^q*{factors}]')), {})
                self.assertEqual(result, expected)
                self.assertEqual(trace, {key: 1})

    def test_unweighted_integral_order_uses_two_negative_ordinary_factors(self):
        key = 'integration.rubiExtension01_02_02_03FactorIntegerGeneral'
        rule = next(r for r in read_rules() if r.id == key)
        source = eval_term(freeze(term('(1+2*x^2)^q*(2-3*x^2+x^4)^(-2)')), {})
        utilities = {'GeQ': lambda a, b: a >= b, 'Sqrt': lambda a: isqrt(a.numerator)}
        trace = Counter()
        result = Downvalues([rule], trace, utilities=utilities).solve(source, lambda b: ('Residual', b))
        expected = eval_term(freeze(term('16*Residual[(1+2*x^2)^q*(2*x^2-2)^(-2)*(2*x^2-4)^(-2)]')), {})
        self.assertEqual(result, expected)
        self.assertEqual(trace, {key: 1})

    def test_complex_biquadratic_keeps_the_conjugate_factors(self):
        for section, weight in (('03', '1'), ('04', 'x^(-2)')):
            with self.subTest(section=section):
                key = f'integration.rubiExtension01_02_02_{section}BiquadraticFactorComplex'
                rule = next(r for r in read_rules() if r.id == key)
                carrier = f'{weight}*(1+x^2)^(1/2)'
                source = eval_term(freeze(term(f'{carrier}*(1+x^4)^(1/2)')), {})
                expected = eval_term(freeze(term(
                    f'{carrier}*(2*x^2+2*I)^(1/2)*(2*x^2-2*I)^(1/2)')), {})
                residuals = []

                def terminal(body):
                    residuals.append(body)
                    return ('Residual', body)

                trace = Counter()
                imaginary_root = eval_term(freeze(term('2*I')), {})
                Downvalues([rule], trace, utilities={'Sqrt': lambda a: imaginary_root if a == -4 else isqrt(a)}).solve(source, terminal)
                self.assertEqual(residuals, [expected])
                self.assertEqual(trace, {key: 1})

    def test_shared_biquadratic_emits_two_ordinary_powers(self):
        for name in ('SharedFactorPositiveEvenReal', 'SharedBiquadraticFactorComplex'):
            with self.subTest(name=name):
                key = 'integration.rubiExtension01_02_02_03' + name
                rule = next(r for r in read_rules() if r.id == key)
                utilities = {'GeQ': lambda a, b: a >= b}
                source = eval_term(freeze(term('(1-x^2)*(1-x^4)^(-3/2)')), {})
                expected = eval_term(freeze(term('(1-x^2)^(-1/2)*(1+x^2)^(-3/2)')), {})
                residuals = []

                def terminal(body):
                    residuals.append(body)
                    return ('Residual', body)

                trace = Counter()
                Downvalues([rule], trace, utilities=utilities).solve(source, terminal)
                self.assertEqual(residuals, [expected])
                self.assertEqual(trace, {key: 1})


if __name__ == '__main__':
    unittest.main()
