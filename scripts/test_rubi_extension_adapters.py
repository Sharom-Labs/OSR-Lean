"""Negative agreement tests for the shared, domain-specific statement readers."""
from csv import DictWriter
from pathlib import Path
import tempfile
import unittest

from check_rubi_extension import (FIELDS, WrittenRule, check_statement, declarations,
                                  ledger, pattern, read_rules, translate_rule)
from rubi_extension_exponentials import check_rubi, NS
from rubi_restated import term


class DomainLedgerTest(unittest.TestCase):
    def test_one_domain_requires_an_explanation_for_the_other(self):
        row = dict.fromkeys(FIELDS, 'example') | {
            'id': 'integration.rubiExtensionExample', 'upstream_status': 'not offered',
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / 'data/rubi-extension.tsv'
            path.parent.mkdir()
            for domain, other in (('real', 'complex'), ('complex', 'real')):
                for gap in ('New chart', f'New chart; no {other}:  ',
                            f'New chart; no {domain}: incompatible range',
                            f'New chart; no {other}: incompatible range'):
                    with path.open('w', newline='') as f:
                        writer = DictWriter(f, FIELDS, delimiter='\t')
                        writer.writeheader()
                        writer.writerow(row | {'gap': gap, 'lean_' + other: ''})
                    if gap.endswith('incompatible range') and f'no {other}:' in gap:
                        self.assertEqual(ledger(root)[row['id']]['lean_' + domain], 'example')
                    else:
                        with self.assertRaisesRegex(ValueError, f'absent {other} theorem'):
                            ledger(root)


class RecordAdapterTest(unittest.TestCase):
    def test_applied_rule_builder_must_agree_on_result_and_guards(self):
        key = 'integration.rubiExtensionExample'
        written = WrittenRule(key, Path('rubi-extension/1.2.2.4.m'),
                              pattern('Int[a_.*x_,x_Symbol]'), term('a*x^2/2'),
                              term('FreeQ[a,x] && NeQ[a,0]'))
        source = '''namespace Fixture
inductive Kind where
  | first | pole

def expr : Kind → Expr
  | .first => .pow (.var "x") (.int 2)
  | .pole => .pow (.var "x") (.int 3)

def build (kind : Kind) (scale : Expr := oneHalf) : CalculusRule where
  id := "integration.rubiExtensionExample"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "a") (.var "x")
  result := .app2 .mul scale (.app2 .mul (.var "a") (expr kind))
  independent := ["a"]
  conditions := [.ne (.var "a") (.int 0)] ++ (match kind with | .pole => [.ne (.var "x") (.int 0)] | _ => [])
  offCutComplex := []

theorem example_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] (build .first) .real := proof
end Fixture
'''
        source = source.replace('def build', 'def oneHalf : Expr := .pow (.int 2) (.int (-1))\n\ndef build')
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            p = root / 'OSR/RubiExtension/Fixture.lean'
            p.parent.mkdir(parents=True)
            data = translate_rule(written, pattern_domain=False)
            row = {'lean_real': 'Fixture.example_holds_real', 'lean_complex': ''}
            p.write_text(source)
            check_statement(declarations(root), written, data, row, root)
            for old, new, error in (
                ('(build .first)', '(build .pole)', 'result differs'),
                ('(.int 2) (.int (-1))', '(.int 3) (.int (-1))', 'result differs'),
                ('[.ne (.var "a") (.int 0)]', '[]', 'conditions differs'),
                ('offCutComplex := []', 'offCutComplex := [.var "x"]', 'chart cuts'),
                ('[] (build .first) .real', '[] (build .first) .complex', 'real CalculusRule'),
            ):
                with self.subTest(new=new):
                    p.write_text(source.replace(old, new))
                    with self.assertRaisesRegex(ValueError, error):
                        check_statement(declarations(root), written, data, row, root)


    def test_cubic_shared_head_bundle_does_not_permit_unrelated_semantics(self):
        key = 'integration.rubiExtension01_02_02_04CubicFirst'
        written = WrittenRule(key, Path('rubi-extension/1.2.2.4.m'),
                              pattern('Int[a_.*x_,x_Symbol]'), term('a*EllipticF[x,1/2]'), term('FreeQ[a,x]'))
        ns = 'OSR.RubiExtension.Trinomials.CubicTerminals'
        source = f'''namespace {ns}
open OSR.Heads

def firstRule : CalculusRule where
  id := "{key}"
  shape := .antideriv
  x := "x"
  body := .app2 .mul (.var "a") (.var "x")
  result := .app2 .mul (.var "a") (.head ⟨"rubi1", "EllipticF"⟩ (.args [.var "x", .app2 .div (.int 1) (.int 2)]))
  independent := ["a"]
  conditions := []

noncomputable def momentHeads : List HeadSemantics := [ellipticF, ellipticE]

theorem firstRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads momentHeads firstRule .real := proof
end {ns}
'''
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            p = root / 'OSR/RubiExtension/Fixture.lean'
            p.parent.mkdir(parents=True)
            data = translate_rule(written, pattern_domain=False)
            row = {'lean_real': ns + '.firstRule_holds_real', 'lean_complex': ''}
            p.write_text(source)
            check_statement(declarations(root), written, data, row, root)
            for bad in ('ellipticE', 'ellipticF, ellipticPi', 'ellipticF, ellipticE, ellipticPi'):
                with self.subTest(bad=bad):
                    p.write_text(source.replace('ellipticF, ellipticE', bad))
                    with self.assertRaisesRegex(ValueError, 'head meanings differ'):
                        check_statement(declarations(root), written, data, row, root)


class ExponentialAdapterTest(unittest.TestCase):
    def test_matched_hyperbolic_checks_the_entire_negated_selector(self):
        source = '''(* Extends Rubi Example.m; not part of released Rubi. *)
(* integration.rubiExtension02_03MatchedHyperbolicSumPositiveMode *)
Int[E^(a_.+b_.*x_)*(g_.*Cosh[a_.+b_.*x_]+f_.*Sinh[a_.+b_.*x_])^n_, x_Symbol] :=
  With[{u=a+b*x, z=-((g-f)/(g+f))*Exp[-2*(a+b*x)], beta=-(n+1)/2},
    ((g*Cosh[a+b*x]+f*Sinh[a+b*x])^n/(Exp[n*u]*(1-z)^n))*
      (Exp[a+b*x]*Exp[n*u]*Hypergeometric2F1[-n,beta,1+beta,z]/((-2*b)*beta))] /;
  FreeQ[{a,b,f,g,n},x] && NeQ[b,0] && NeQ[g+f,0] && Not[IntegerQ[n]] && Not[GtQ[g-f,0] && LtQ[g+f,0]]
'''
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            p = root / 'rubi-extension/2.3.m'
            p.parent.mkdir()
            p.write_text(source)
            check_rubi(next(read_rules(root)))
            for old, new, error in (
                ('Not[GtQ[g-f,0] && LtQ[g+f,0]]', 'GtQ[g-f,0] && LtQ[g+f,0]', 'guards'),
                ('LtQ[g+f,0]', 'LtQ[g-f,0]', 'guards'),
                ('1+beta,z', '1-beta,z', 'result'),
            ):
                with self.subTest(new=new):
                    p.write_text(source.replace(old, new))
                    with self.assertRaisesRegex(ValueError, f'{error} differs'):
                        check_rubi(next(read_rules(root)))

    def test_lean_kernel_must_match_even_under_the_same_name(self):
        rule = WrittenRule('integration.rubiExtension06_07NormalizeLinearSinh',
                           Path('rubi-extension/6.7.m'),
                           pattern('Int[F_^ex_*(f_.*Cosh[d_.+e_.*x_])^p_*g_.*Sinh[d_.+e_.*x_],x_Symbol]'),
                           term('g/2*(Int[Exp[ex*Log[F]+(d+e*x)]*(f*Cosh[d+e*x])^p,x]'
                                '-Int[Exp[ex*Log[F]-(d+e*x)]*(f*Cosh[d+e*x])^p,x])'),
                           term('LinearQ[ex,x] && FreeQ[{F,d,e,f,g,p},x] && NeQ[F,0]'))
        source = '''namespace OSR.RubiExtension.Exponentials

theorem normalize_linear_angle_modes (L : TrigAndExpLaws I)
    {w u U V G H : 𝕜 → 𝕜} {a b t : 𝕜}
    (hV : V t = a * I.exp (u t) + b * I.exp (-u t))
    (hG : HasDerivAt G (I.exp (w t + u t) * U t) t)
    (hH : HasDerivAt H (I.exp (w t - u t) * U t) t) :
    HasDerivAt (fun x => a * G x + b * H x) (I.exp (w t) * (U t * V t)) t := by
  exact proof
end OSR.RubiExtension.Exponentials
'''
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            p = root / 'OSR/RubiExtension/Fixture.lean'
            p.parent.mkdir(parents=True)
            p.write_text(source)
            row = {'lean_real': NS + 'normalize_linear_angle_modes', 'lean_complex': ''}
            check_statement(declarations(root), rule, None, row, root)
            p.write_text(source.replace('a * G x + b * H x', 'a * H x + b * G x'))
            with self.assertRaisesRegex(ValueError, 'kernel statement differs'):
                check_statement(declarations(root), rule, None, row, root)
            with self.assertRaisesRegex(ValueError, 'expected the real exponential kernel'):
                check_statement(declarations(root), rule, None,
                                row | {'lean_real': NS + 'normalize_two_angle_orders'}, root)


class ConditionalAdapterTest(unittest.TestCase):
    def test_wrong_open_condition_or_chart_is_rejected(self):
        from dataclasses import replace
        from check_rubi_extension import check_conditional
        from rubi_extension_conditional import ConditionalForm

        key = 'integration.rubiExtensionExampleOpenChart'
        rhs = ('With[{u=x-a},ConditionalExpression[With[{v=Log[u]},v],'
               'Unequal[u,0] && Less[Abs[Arg[u]],Pi]]]')
        rule = WrittenRule(key, Path('rubi-extension/example.m'),
                           pattern('Int[1/(x_-a_),x_Symbol]'), term(rhs), term('FreeQ[a,x]'))
        signature = '(positive : Bool) : Prop := ∀ a x : ℂ, x - a ∈ Complex.slitPlane → True'
        schema = ConditionalForm('Int[1/(x_-a_),x]', rhs, 'FreeQ[a,x]',
                                 {'complex': ('Fixture.direct', ': chart true')}, {'Fixture.chart': signature})
        row = {'lean_real': '', 'lean_complex': 'Fixture.direct'}
        fixture = '''namespace Fixture

def chart (positive : Bool) : Prop := ∀ a x : ℂ, x - a ∈ Complex.slitPlane → True

theorem direct : chart true := proof

theorem other : chart false := proof

end Fixture
'''
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            p = root / 'OSR/RubiExtension/Fixture.lean'
            p.parent.mkdir(parents=True)
            p.write_text(fixture)
            index = declarations(root)
            check_conditional(index, rule, row, schema)
            for old, new, field in (
                ('Less[Abs[Arg[u]],Pi]', 'Less[Abs[Arg[u]],2*Pi]', 'condition'),
                ('v=Log[u]', 'v=Log[-u]', 'value'),
                ('u=x-a', 'u=a-x', 'local bindings'),
            ):
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, field):
                    check_conditional(index, replace(rule, result=term(rhs.replace(old, new))), row, schema)
            with self.assertRaisesRegex(ValueError, 'expected the complex conditional theorem'):
                check_conditional(index, rule, row | {'lean_complex': 'Fixture.other'}, schema)
            for old, new, field in (
                ('chart true', 'chart false', 'theorem statement'),
                ('x - a ∈ Complex.slitPlane', 'x ≠ a', 'chart definition'),
            ):
                p.write_text(fixture.replace(old, new))
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, field):
                    check_conditional(declarations(root), rule, row, schema)


class SplitPolesTest(unittest.TestCase):
    def test_wrong_coefficient_or_missing_condition_is_rejected(self):
        from dataclasses import replace

        from rubi_extension_split_poles import SCHEMAS

        rules = {r.id: r for r in read_rules()}
        for schema in SCHEMAS:
            rule = rules[schema.ID]
            schema.check_rubi(rule)
            for old, new in (('(s+k+1)/2', '(s+k)/2'), ('(-1/p)^s', '(1/p)^s'), ('OddQ[r+s-j]', 'EvenQ[r+s-j]')):
                changed = replace(rule, result=term(schema.result.replace(old, new)))
                with self.subTest(rule=schema.ID, old=old), self.assertRaisesRegex(ValueError, 'result differs'):
                    schema.check_rubi(changed)
            with self.assertRaisesRegex(ValueError, 'selectors differs'):
                schema.check_rubi(replace(rule, guards=rule.guards[:-1]))


if __name__ == '__main__':
    unittest.main()
