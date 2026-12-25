module

public import OSR.Rubi.Chapter04.Section04_03_04_01.StatedRules001To015
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.Sine
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.var "A") (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.var "x")) (.var "m")))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.var "A") (.var "C"),
    .ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 19624
  description := "RUBI 4.3.4.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):1" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#1"

/-- integration.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "a") (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13146
  description := "RUBI 4.3.4.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):12" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#12"

/-- integration.rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 12921
  description := "RUBI 4.3.4.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):13" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#13"

/-- integration.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.var "x")) (.var "m")))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.var "A") (.var "C"),
    .ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 19368
  description := "RUBI 4.3.4.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):2" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#2"

/-- integration.rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12829
  description := "RUBI 4.3.4.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):3" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#3"

/-- integration.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13060
  description := "RUBI 4.3.4.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):4" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion_holds_real_integer_exponents : rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.conditions rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.body rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.result rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Real.sin_add (env "c")] <;> ring1)
      | (rw [Real.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

theorem rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion_holds_complex_integer_exponents : rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.conditions rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.body rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.result rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp [rubi04_03_04_01Rule009QuadraticBinomialInTanOverTanExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] at hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.const_mul _).sub (hΦ2.const_mul _)
        | exact (hΦ1.mul_const _).add (hΦ2.mul_const _)
        | (trace_state; sorry)) ?_
    first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | (rw [Complex.sin_add (env "c")] <;> ring1)
      | (rw [Complex.cos_add (env "c")] <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2)
           | linear_combination (mul_inv_cancel₀ hc.2.1)
           | linear_combination (mul_inv_cancel₀ hc.2.2))
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_04_01Rule008QuadraticInTanOverTanReduction_holds_real_integer_exponents : rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.conditions rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.body rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.result rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (env "B")).add (hΦ1.const_mul (env "A"))).add (hΦ2.const_mul (env "C")))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_03_04_01Rule008QuadraticInTanOverTanReduction_holds_complex_integer_exponents : rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.conditions rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.body rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.result rubi04_03_04_01Rule008QuadraticInTanOverTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (env "B")).add (hΦ1.const_mul (env "A"))).add (hΦ2.const_mul (env "C")))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_04_01Rule008QuadraticInTanOverTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.conditions rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.body rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.result rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (((env "a" * env "A") + (env "b" * env "B") + ((-1 : ℝ) * env "a" * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (((env "A" * (env "b" ^ 2)) + ((-1 : ℝ) * env "a" * env "b" * env "B") + ((env "a" ^ 2) * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.conditions rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.body rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.result rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (((env "a" * env "A") + (env "b" * env "B") + ((-1 : ℂ) * env "a" * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (((env "A" * (env "b" ^ 2)) + ((-1 : ℂ) * env "a" * env "b" * env "B") + ((env "a" ^ 2) * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_04_01Rule007QuadraticInTanOverLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.conditions rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.body rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.result rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * env "A") + (env "b" * env "B") + ((-1 : ℝ) * env "a" * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul ((-1 : ℝ) * ((env "A" * env "b") + ((-1 : ℝ) * env "a" * env "B") + ((-1 : ℝ) * env "b" * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹))).add (hΦ2.const_mul (((env "A" * (env "b" ^ 2)) + ((-1 : ℝ) * env "a" * env "b" * env "B") + ((env "a" ^ 2) * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.conditions rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.body rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.result rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (((env "a" * env "A") + (env "b" * env "B") + ((-1 : ℂ) * env "a" * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul ((-1 : ℂ) * ((env "A" * env "b") + ((-1 : ℂ) * env "a" * env "B") + ((-1 : ℂ) * env "b" * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹))).add (hΦ2.const_mul (((env "A" * (env "b" ^ 2)) + ((-1 : ℂ) * env "a" * env "b" * env "B") + ((env "a" ^ 2) * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_04_01Rule010QuadraticInTanOverLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.conditions rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.body rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.result rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (env "a" * (env "A" + ((-1 : ℝ) * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul ((-1 : ℝ) * env "b" * (env "A" + ((-1 : ℝ) * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹))).add (hΦ2.const_mul ((((env "a" ^ 2) * env "C") + (env "A" * (env "b" ^ 2))) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

theorem rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.conditions rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.body rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.result rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity) | (trace_state; sorry)
  · simp only [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((((hasDerivAt_id t).const_mul (env "a" * (env "A" + ((-1 : ℂ) * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul ((-1 : ℂ) * env "b" * (env "A" + ((-1 : ℂ) * env "C")) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹))).add (hΦ2.const_mul ((((env "a" ^ 2) * env "C") + (env "A" * (env "b" ^ 2))) * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_04_01Rule011QuadraticBinomialInTanOverLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.sinh_eq, Complex.cosh_eq, Complex.tanh_eq_sinh_div_cosh, Complex.exp_neg, mul_add, two_mul,
          Complex.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.conditions
    rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.result rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.integrals
    rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs
  intro env hc t hF
  have hAC : env "A" = env "C" := by
    have h := hc (.eq (.var "A") (.var "C")) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW : env "b" * env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
        (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "b" * Real.tan (env "e" + env "f" * t)),
      m < 0 → env "a" + u ≠ 0 := by
    by_cases hm : m < 0
    · have hcont : ContinuousAt (fun u : ℝ => env "a" + u)
          (env "b" * Real.tan (env "e" + env "f" * t)) := by fun_prop
      filter_upwards [hcont.tendsto.eventually (eventually_ne_nhds (hA0 hm))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hm
  have hsub : substitutedValueAt FieldInterpretation.real env rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs "x" "I1" t =
      env "b" * Real.tan (env "e" + env "f" * t) := by
    simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).1]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.real, hkm] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hW]
    · simp only [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m)
          (env "b" * Real.tan (env "e" + env "f" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm]
      have hL : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hT := ((Real.hasDerivAt_tan hc0).comp t hL).const_mul (env "b")
      have h := (hΦ'.comp t hT).const_mul (env "A" * (env "b" * env "f")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs Φ "x" w) rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.result) =
          fun w => env "A" * (env "b" * env "f")⁻¹ *
            Φ "I1" (env "b" * Real.tan (env "e" + env "f" * w)) := by
        funext w
        simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body =
          (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Real.tan (env "e" + env "f" * t) ^ 2) := by
        simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
      rw [hEF, ← hAC]
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
      have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
      have hf : env "f" ≠ 0 := right_ne_zero_of_mul hW
      rw [Real.tan_eq_sin_div_cos]
      generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * t) /
        Real.cos (env "e" + env "f" * t))) ^ m = P
      generalize Real.sin (env "e" + env "f" * t) = S at hsc ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hc0 hsc ⊢
      field_simp
      linear_combination (-(env "A" * P)) * hsc

theorem rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.Holds .complex := by
  show SubstitutionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.conditions
    rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.result rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.integrals
    rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs
  intro env hc t hF
  have hAC : env "A" = env "C" := by
    have h := hc (.eq (.var "A") (.var "C")) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW : env "b" * env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
        (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
    tauto
  obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℂ in 𝓝 (env "b" * Complex.tan (env "e" + env "f" * t)),
      m < 0 → env "a" + u ≠ 0 := by
    by_cases hm : m < 0
    · have hcont : ContinuousAt (fun u : ℂ => env "a" + u)
          (env "b" * Complex.tan (env "e" + env "f" * t)) := by fun_prop
      filter_upwards [hcont.tendsto.eventually (eventually_ne_nhds (hA0 hm))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hm
  have hsub : substitutedValueAt FieldInterpretation.complex env rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs "x" "I1" t =
      env "b" * Complex.tan (env "e" + env "f" * t) := by
    simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.complex]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.complex, (hD w hw).1]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.complex, hkm] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_complex_neg_one, hW]
    · simp only [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m)
          (env "b" * Complex.tan (env "e" + env "f" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.complex, hkm]
      have hL : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hT := ((Complex.hasDerivAt_tan hc0).comp t hL).const_mul (env "b")
      have h := (hΦ'.comp t hT).const_mul (env "A" * (env "b" * env "f")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.complex
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs Φ "x" w) rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.result) =
          fun w => env "A" * (env "b" * env "f")⁻¹ *
            Φ "I1" (env "b" * Complex.tan (env "e" + env "f" * w)) := by
        funext w
        simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body =
          (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Complex.tan (env "e" + env "f" * t) ^ 2) := by
        simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
      rw [hEF, ← hAC]
      have hsc := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
      have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
      have hf : env "f" ≠ 0 := right_ne_zero_of_mul hW
      rw [Complex.tan_eq_sin_div_cos]
      generalize (env "a" + env "b" * (Complex.sin (env "e" + env "f" * t) /
        Complex.cos (env "e" + env "f" * t))) ^ m = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hsc ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hc0 hsc ⊢
      field_simp
      linear_combination (-(env "A" * P)) * hsc

theorem Section04_03_04_01.hasDerivAt_cot_linear_complex {e f t : ℂ} (hs : Complex.sin (e + f * t) ≠ 0) :
    HasDerivAt (fun w => Complex.cot (e + f * w)) (-f / Complex.sin (e + f * t) ^ 2) t := by
  have hL : HasDerivAt (fun w => e + f * w) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have h := ((Complex.hasDerivAt_cos (e + f * t)).div (Complex.hasDerivAt_sin (e + f * t)) hs).comp
    t hL
  have hf : (fun w => Complex.cot (e + f * w)) =
      (Complex.cos / Complex.sin) ∘ fun w => e + f * w := by
    funext v; simp [Complex.cot_eq_cos_div_sin]
  rw [hf]
  refine h.congr_deriv ?_
  have := Complex.sin_sq_add_cos_sq (e + f * t)
  field_simp
  linear_combination -f * this

theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.conditions
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs
  intro env hc t hF
  have hAC : env "A" = env "C" := by
    have h := hc (.eq (.var "A") (.var "C")) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW : env "b" * env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        (m < 0 → env "a" + env "b" * Real.cot (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "b" * Real.cot (env "e" + env "f" * t)),
      m < 0 → env "a" + u ≠ 0 := by
    by_cases hm : m < 0
    · have hcont : ContinuousAt (fun u : ℝ => env "a" + u)
          (env "b" * Real.cot (env "e" + env "f" * t)) := by fun_prop
      filter_upwards [hcont.tendsto.eventually (eventually_ne_nhds (hA0 hm))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hm
  have hsub : substitutedValueAt FieldInterpretation.real env rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs "x" "I1" t =
      env "b" * Real.cot (env "e" + env "f" * t) := by
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).1]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.real, hkm] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hW]
    · simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.cot (env "e" + env "f" * t)) ^ m)
          (env "b" * Real.cot (env "e" + env "f" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm]
      have hL : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hT := (Toolkit.hasDerivAt_real_cot_linear hc0).const_mul (env "b")
      have h := (hΦ'.comp t hT).const_mul (-env "A" * (env "b" * env "f")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs Φ "x" w) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result) =
          fun w => -env "A" * (env "b" * env "f")⁻¹ *
            Φ "I1" (env "b" * Real.cot (env "e" + env "f" * w)) := by
        funext w
        simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body =
          (env "a" + env "b" * Real.cot (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Real.cot (env "e" + env "f" * t) ^ 2) := by
        simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
      rw [hEF, ← hAC]
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
      have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
      have hf : env "f" ≠ 0 := right_ne_zero_of_mul hW
      rw [Real.cot_eq_cos_div_sin]
      generalize (env "a" + env "b" * (Real.cos (env "e" + env "f" * t) /
        Real.sin (env "e" + env "f" * t))) ^ m = P
      generalize Real.sin (env "e" + env "f" * t) = S at hc0 hsc ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hsc ⊢
      field_simp
      linear_combination (-(env "A" * P)) * hsc

theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.Holds .complex := by
  show SubstitutionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.conditions
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs
  intro env hc t hF
  have hAC : env "A" = env "C" := by
    have h := hc (.eq (.var "A") (.var "C")) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW : env "b" * env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body →
      Complex.sin (env "e" + env "f" * w) ≠ 0 ∧
        (m < 0 → env "a" + env "b" * Complex.cot (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
    tauto
  obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℂ in 𝓝 (env "b" * Complex.cot (env "e" + env "f" * t)),
      m < 0 → env "a" + u ≠ 0 := by
    by_cases hm : m < 0
    · have hcont : ContinuousAt (fun u : ℂ => env "a" + u)
          (env "b" * Complex.cot (env "e" + env "f" * t)) := by fun_prop
      filter_upwards [hcont.tendsto.eventually (eventually_ne_nhds (hA0 hm))] with u hu
      exact fun _ => hu
    · exact Filter.Eventually.of_forall fun _ h => absurd h hm
  have hsub : substitutedValueAt FieldInterpretation.complex env rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs "x" "I1" t =
      env "b" * Complex.cot (env "e" + env "f" * t) := by
    simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.complex]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.complex, (hD w hw).1]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simpa [Defined, eval, FieldInterpretation.complex, hkm] using hu
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_complex_neg_one, hW]
    · simp only [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Complex.cot (env "e" + env "f" * t)) ^ m)
          (env "b" * Complex.cot (env "e" + env "f" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.complex, hkm]
      have hL : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hT := (Section04_03_04_01.hasDerivAt_cot_linear_complex hc0).const_mul (env "b")
      have h := (hΦ'.comp t hT).const_mul (-env "A" * (env "b" * env "f")⁻¹)
      have hfun : (fun w => eval FieldInterpretation.complex
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals.map (·.1))
            rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs Φ "x" w) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result) =
          fun w => -env "A" * (env "b" * env "f")⁻¹ *
            Φ "I1" (env "b" * Complex.cot (env "e" + env "f" * w)) := by
        funext w
        simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
      rw [hfun]
      refine h.congr_deriv ?_
      have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body =
          (env "a" + env "b" * Complex.cot (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Complex.cot (env "e" + env "f" * t) ^ 2) := by
        simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
      rw [hEF, ← hAC]
      have hsc := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
      have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
      have hf : env "f" ≠ 0 := right_ne_zero_of_mul hW
      rw [Complex.cot_eq_cos_div_sin]
      generalize (env "a" + env "b" * (Complex.cos (env "e" + env "f" * t) /
        Complex.sin (env "e" + env "f" * t))) ^ m = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hc0 hsc ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hsc ⊢
      field_simp
      linear_combination (-(env "A" * P)) * hsc

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.conditions rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2)))
      (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hAC : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
    field_simp; linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
      (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w hw).2
    simp [Defined, eval, FieldInterpretation.real, em1, (hD w hw).1]
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m +
        1) * (env "a" + -env "b" * Real.tan (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result) = fun w => -env "C" * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Real.tan (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1, hAC]
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = Q
    field_simp
    ring

theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.conditions rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2)))
      (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hAC : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
    field_simp; linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
      (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w hw).2
    simp [Defined, eval, FieldInterpretation.complex, em1, (hD w hw).1]
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.tan (env "e" + env "f" * t)) ^ (m + 1) *
        (env "a" + -env "b" * Complex.tan (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result) = fun w => -env "C" * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
            (env "A" + env "C" * Complex.tan (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1, hAC]
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = Q
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.conditions rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.body
    rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.result rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")))
      (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
    field_simp; linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w hw).2
    simp [Defined, eval, FieldInterpretation.real, em1, (hD w hw).1] at h ⊢
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m +
        1) *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
            Real.tan (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.body =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
            (env "A" + env "B" * Real.tan (env "e" + env "f" * t) + env "C" *
            (Real.tan (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1, hA]
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = Q
    field_simp
    ring

theorem rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.conditions rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.body
    rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.result rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")))
      (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
    field_simp; linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := (hD w hw).2
    simp [Defined, eval, FieldInterpretation.complex, em1, (hD w hw).1] at h ⊢
    exact fun h' => h (by omega)
  · filter_upwards with w
    simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.tan (env "e" + env "f" * t)) ^ (m + 1) *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
            Complex.tan (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.body =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
            (env "A" + env "B" * Complex.tan (env "e" + env "f" * t) + env "C" *
            (Complex.tan (env "e" + env "f" * t)) ^ 2) := by
      simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    rw [e1, hA]
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = Q
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
      ((env "a") ^ 2 * env "C") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn2 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn3_0 : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hn2, hn3_0,
        hn3_1, hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        (((env "b" * env "B") + (env "a" * (env "A" + ((-1) * env "C")))) +
        (((-1) *
        (((env "A" * env "b") + (((-1) * env "a") * env "B")) + (((-1) * env "b") * env "C"))) *
        Real.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result) =
            fun w => (((((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C")) *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "A" + (env "B" * Real.tan ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
      ((env "a") ^ 2 * env "C") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn2 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate])
  have hn3_0 : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hn2, hn3_0,
        hn3_1, hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        (((env "b" * env "B") + (env "a" * (env "A" + ((-1) * env "C")))) +
        (((-1) *
        (((env "A" * env "b") + (((-1) * env "a") * env "B")) + (((-1) * env "b") * env "C"))) *
        Complex.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result) =
            fun w => (((((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C")) *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "A" + (env "B" * Complex.tan ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.conditions rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.body
    rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.result rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate])
  have hn2 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate])
  have hn3_0 : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hn2, hn3_0,
        hn3_1, hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((env "a" * (env "A" + ((-1) * env "C"))) +
        (((-1) * ((env "A" * env "b") + (((-1) * env "b") * env "C"))) *
        Real.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.result) =
            fun w => ((((env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C")) *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "A" + (env "C" * (Real.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.conditions rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.body
    rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.result rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate])
  have hn2 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate])
  have hn3_0 : env "b" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hn2, hn3_0,
        hn3_1, hn3_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((env "a" * (env "A" + ((-1) * env "C"))) +
        (((-1) * ((env "A" * env "b") + (((-1) * env "b") * env "C"))) *
        Complex.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.result) =
            fun w => ((((env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C")) *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            ((((env "b" * env "f") * (env "m" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((1 * (((env "a") ^ 2 + (env "b") ^ 2))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "A" + (env "C" * (Complex.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution
  _root_.OSR.Rubi.rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.4.1 #1: rewriting as another integral. -/
theorem rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.conditions
      rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body
      rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.result rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.integrals
        rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A, env
    "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hb, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.tanDefined (e + f * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (e + f * x)) m := by tauto
  have h2 : P.powDefined (a + 1 * (b * I.tan (e + f * t))) m := by simpa using hb2.self_of_nhds
  refine ⟨⟨hb1, by simpa using K.defined_affine_nhds h2⟩, fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  refine ((h1.comp t ((tand e f t hb1.self_of_nhds).const_mul b)).const_mul _).congr_deriv ?_
  field_simp

theorem rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_real : rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_complex : rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

omit [CharZero 𝕜] in
/-- 4.3.4.1 #2: rewriting as another integral. -/
theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd2 : ∀ a b t, I.fnDefined .cot (a + b * t) →
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(1 + I.fn .cot (a + b * t) ^ 2) * b) t) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.conditions
      rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.body
      rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.result rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.integrals
        rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A, env
    "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hb, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.fnDefined .cot (e + f * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .cot (e + f * x)) m := by tauto
  have h2 : P.powDefined (a + 1 * (b * I.fn .cot (e + f * t))) m := by simpa using hb2.self_of_nhds
  refine ⟨⟨hb1, by simpa using K.defined_affine_nhds h2⟩, fun Φ h1 => ⟨Or.inl ⟨hb, hf⟩, ?_⟩⟩
  refine ((h1.comp t ((cotd2 e f t hb1.self_of_nhds).const_mul b)).const_mul _).neg.congr_deriv ?_
  field_simp

theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_real : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03.hasDerivAt_real_cot_linear

theorem rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_complex : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03.hasDerivAt_complex_cot_linear

/-- 4.3.4.1 #3: raising `m` by 1. -/
theorem rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.conditions
      rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.body
      rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.result rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  field_simp
  subst hz2
  clear hn1 hg1 hb20
  grind

theorem rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_real : rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_complex : rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

/-- 4.3.4.1 #4: raising `m` by 1. -/
theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.conditions
      rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.body
      rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.result rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  field_simp
  subst hz2
  clear hn1 hg1 hb20
  grind

theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_real : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_complex : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

omit [CharZero 𝕜] in
/-- 4.3.4.1 #12: raising `m` by 1. -/
theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.conditions
      rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.body
      rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.result rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : A * b ^ 2 + -(a * b * B) + a ^ 2 * C = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

omit [CharZero 𝕜] in
/-- 4.3.4.1 #13: raising `m` by 1. -/
theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.conditions
      rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.body
      rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.result rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hn2, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : A * b ^ 2 + a ^ 2 * C = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_real : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_complex : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

/-- 4.3.4.1 #14: rewriting as another integral. -/
theorem rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.conditions
      rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.body
      rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.result rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn4, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : A * b ^ 2 + -(a * b * B) + a ^ 2 * C = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hn4 hb20
  grind

theorem rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction_holds_real : rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction_holds_complex : rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .complex :=
  rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction_holds_real_integer_exponents : rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.conditions rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.body
    rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.result rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.integrals
  intro env hc t hF
  have hn2_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction])
  have hn2_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction])
  have hn2_2 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, hn2_0, hn2_1,
        hn2_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "A" + ((-1) * env "C")) + (env "B" * Real.tan ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.result) =
            fun w => ((env "C" *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 1)))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "A" + (env "B" * Real.tan ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction_holds_complex_integer_exponents : rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.conditions rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.body
    rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.result rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.integrals
  intro env hc t hF
  have hn2_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction])
  have hn2_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction])
  have hn2_2 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, hn2_0, hn2_1,
        hn2_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "A" + ((-1) * env "C")) + (env "B" * Complex.tan ((env "e" + (env "f" * t)))))) t :=
        by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.result) =
            fun w => ((env "C" *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 1)))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "A" + (env "B" * Complex.tan ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule014PowerOfLinearInTanTimesQuadraticInTanReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

/-- 4.3.4.1 #15: rewriting as another integral. -/
theorem rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions
      rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body
      rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : A * b ^ 2 + a ^ 2 * C = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hn4 hb20
  grind

theorem rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_real : rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_complex : rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .complex :=
  rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_real_integer_exponents : rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body
    rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals
  intro env hc t hF
  have hn2_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
  have hn2_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
  have hn2_2 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, hn2_0, hn2_1,
        hn2_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result) =
            fun w => ((env "C" *
            ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 1)))⁻¹) +
            ((env "A" + ((-1) * env "C")) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body =
        ((env "a" + (env "b" * Real.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "A" + (env "C" * (Real.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Real.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) ^ m = P
    generalize Real.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_complex_integer_exponents : rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body
    rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals
  intro env hc t hF
  have hn2_0 : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
  have hn2_1 : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
  have hn2_2 : env "m" + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 1)) (.int 0)) (by simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, hn2_0, hn2_1,
        hn2_2] at h ⊢
    tauto
  · simp only [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result) =
            fun w => ((env "C" *
            ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 1)))⁻¹) +
            ((env "A" + ((-1) * env "C")) * Φ "I1" w) := by
      funext w
      simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body =
        ((env "a" + (env "b" * Complex.tan ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "A" + (env "C" * (Complex.tan ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_03_04_01Rule015PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisj : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisjE : env "a" + env "b" * Complex.tan (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn2_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) ^ m = P
    generalize Complex.tan (env "e" + env "f" * t) = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction.conditions rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction.body rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction.result rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A,
      env "B" = B, env "C" = C at *
  obtain ⟨H1, Ho1, hq1, H2, H3, H4, H5⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 0 1
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-1 : 𝕜) ≠ 0) (by linear_combination h0 - (-1) * Ho1'))
  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  have hn3 : 2 * a ^ 2 * m ≠ 0 := by
    rw [show 2 * a ^ 2 * m = 2 * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨H9, hp2.1⟩, H9⟩, ⟨⟨⟨⟨H9, H9, H7⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * I.tan (e + f * x) *
      (A * a * I.tan (e + f * x) + A * b * m * I.tan (e + f * x) ^ 2 + A * b * I.tan
      (e + f * x) ^ 2 + B * a * m - B * a - B * b * I.tan (e + f * x) + 2 * C * a * m * I.tan
      (e + f * x) - C * a * I.tan (e + f * x) + C * b * m * I.tan (e + f * x) ^ 2 - C * b * I.tan
      (e + f * x) ^ 2))) / (2 * m * a ^ 2 * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction_holds_complex : rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .complex := rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "A" = A,
      env "C" = C at *
  obtain ⟨H1, Ho1, hq1, H2, H3, H4⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 0 1
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-1 : 𝕜) ≠ 0) (by linear_combination h0 - (-1) * Ho1'))
  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  have hn3 : 2 * a ^ 2 * m ≠ 0 := by
    rw [show 2 * a ^ 2 * m = 2 * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hv1)
  refine ⟨⟨⟨H7, hp2.1⟩, H7⟩, ⟨⟨⟨⟨H7, H7, H6⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * I.tan (e + f * x) ^ 2 *
      (A * a + A * b * m * I.tan (e + f * x) + A * b * I.tan (e + f * x) + 2 * C * a * m - C * a +
      C * b * m * I.tan (e + f * x) - C * b * I.tan (e + f * x)))) / (2 * m * a ^ 2 *
      (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_complex : rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .complex := rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_complex_integer_exponents : rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution, rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_complex : rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution, rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_real : rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution, rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_real_integer_exponents : rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution, rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule001PowerOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction_holds_complex_integer_exponents : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction_holds_complex : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction_holds_real : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction_holds_real_integer_exponents : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_complex_integer_exponents : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_complex : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_real : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_real_integer_exponents : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h2 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution_holds_complex_integer_exponents : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution, rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution_holds_complex : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution, rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution_holds_real : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution, rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution_holds_real_integer_exponents : rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution, rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule002PowerOfLinearInCotTimesQuadraticBinomialInCotSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting_holds_complex_integer_exponents : rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting, rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting_holds_complex : rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting, rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting_holds_real : rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting, rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting_holds_real_integer_exponents : rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting, rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule003PowerOfLinearInTanTimesQuadraticInTanRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting_holds_complex_integer_exponents : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting, rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting_holds_complex : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting, rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting_holds_real : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting, rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting_holds_real_integer_exponents : rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting, rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_04_01Rule004PowerOfLinearInTanTimesQuadraticBinomialInTanRewritingNondegenerate_holds_real_integer_exponents
