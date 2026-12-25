module

public import OSR.Rubi.Chapter04.Section04_03_01_01.StatedRules001To015
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Sine
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.1: proofs (core v2 layout, docs/core-v2.md) -/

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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

/-- integration.rubi04_03_01_01Rule013PowerOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13057
  description := "RUBI 4.3.1.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:11" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#11"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.body (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10

  have guard0 := hcs (rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.conditions[0]!) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate])
  norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.conditions[1]!) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate])
  norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : n < -1 := by nextBound guard1
  have guard2 := hcs (rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.conditions[2]!) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate])
  norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ n := by nextDom
  have power0_1 : (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^(n + (1)) = (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^n * (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t))))) n 1 dom0)
  try simp only [power0_1]
  generalize (env "a" + (env "b" * (Real.tan (env "c" + (env "d" * t)))))^n = W0
  have hc : Real.cos (env "c" + (env "d" * t)) ≠ 0 := by assumption
  have secant : (Real.cos (env "c" + (env "d" * t)) ^ 2)⁻¹ = 1 + (Real.tan (env "c" + (env "d" * t)))^2 := by
    rw [← one_div]
    apply (div_eq_iff (pow_ne_zero 2 hc)).mpr
    exact (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
  simp only [secant]
  generalize Real.tan (env "c" + (env "d" * t)) = Y at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_01_01Rule008PowerOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 12915
  description := "RUBI 4.3.1.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:6" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#6"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_01_01Rule001TanPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["b", "c", "d", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12824
  description := "RUBI 4.3.1.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:1" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#1"

/-- integration.rubi04_03_01_01Rule012PowerOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12825
  description := "RUBI 4.3.1.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:10" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#10"

/-- integration.rubi04_03_01_01Rule006SquareOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.var "x")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13141
  description := "RUBI 4.3.1.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:5" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#5"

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

theorem rubi04_03_01_01Rule014OneOverLinearInTanReduction_holds_real_integer_exponents : rubi04_03_01_01Rule014OneOverLinearInTanReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_01_01Rule014OneOverLinearInTanReduction.conditions rubi04_03_01_01Rule014OneOverLinearInTanReduction.body rubi04_03_01_01Rule014OneOverLinearInTanReduction.result rubi04_03_01_01Rule014OneOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (env "a" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (env "b" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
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

theorem rubi04_03_01_01Rule014OneOverLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_01_01Rule014OneOverLinearInTanReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_01_01Rule014OneOverLinearInTanReduction.conditions rubi04_03_01_01Rule014OneOverLinearInTanReduction.body rubi04_03_01_01Rule014OneOverLinearInTanReduction.result rubi04_03_01_01Rule014OneOverLinearInTanReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> first | tauto | (trace_state; sorry)
  · simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (((hasDerivAt_id t).const_mul (env "a" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)).add (hΦ1.const_mul (env "b" * (((env "a" ^ 2) + (env "b" ^ 2)))⁻¹)))
    convert hD using 1
    · funext v
      simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals first | ring1 | (trace_state; sorry)
    · simp [rubi04_03_01_01Rule014OneOverLinearInTanReduction, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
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

theorem rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.body
    rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simpa [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hc0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, FieldInterpretation.real] using hD w hw
  · filter_upwards [hF] with w hw
    simp [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hd, hD w hw]
  · simp only [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (Real.tan (env "c" + env "d" * t)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.result) =
        fun w => (env "a" ^ 2 - env "b" ^ 2) * w +
          env "b" ^ 2 * Real.tan (env "c" + env "d" * w) * (env "d")⁻¹ +
          2 * env "a" * env "b" * Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.body =
        (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) ^ 2 := by
      simp [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hT := (Real.hasDerivAt_tan hc0).comp t hL
    refine ((((hasDerivAt_id t).const_mul _).add ((hT.const_mul _).mul_const _)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Real.tan_eq_sin_div_cos]
    generalize Real.sin (env "c" + env "d" * t) = S at hsc ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hc0 hsc ⊢
    field_simp
    linear_combination (-(env "b") ^ 2) * hsc

theorem rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.body
    rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.body →
      Complex.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simpa [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hc0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, FieldInterpretation.complex] using hD w hw
  · filter_upwards [hF] with w hw
    simp [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hd, hD w hw]
  · simp only [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (Complex.tan (env "c" + env "d" * t)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.result) =
        fun w => (env "a" ^ 2 - env "b" ^ 2) * w +
          env "b" ^ 2 * Complex.tan (env "c" + env "d" * w) * (env "d")⁻¹ +
          2 * env "a" * env "b" * Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate.body =
        (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) ^ 2 := by
      simp [rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hT := (Complex.hasDerivAt_tan hc0).comp t hL
    refine ((((hasDerivAt_id t).const_mul _).add ((hT.const_mul _).mul_const _)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    have hsc := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Complex.tan_eq_sin_div_cos]
    generalize Complex.sin (env "c" + env "d" * t) = S at hsc ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hc0 hsc ⊢
    field_simp
    linear_combination (-(env "b") ^ 2) * hsc

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.conditions rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "n" + -1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
      (.int 1)))) (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hn : env "n" = (j : _) := (intValue?_eq_some_iff _ _).1 hkn
  have hgt : (1 : ℝ) < env "n" := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hjpos : 1 < j := by
    rw [hn] at hgt; exact_mod_cast hgt
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj2 : ¬ j - 2 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have en2 : intValue? (env "n" + -2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hj0] at h
    exact h
  have hc0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.real, en2, hj2, hD w hw]
  · filter_upwards [hF] with w hw
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, en1,
      hj1, hd, hn1, hD w hw]
  · simp only [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" * Real.tan (env "c" + env "d" * t)) ^ (j - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, en2]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result) =
        fun w => env "b" * (env "b" * Real.tan (env "c" + env "d" * w)) ^ (j - 1) *
            (env "d" * (env "n" + -1))⁻¹ + -env "b" ^ 2 * Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, en1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body =
        (env "b" * Real.tan (env "c" + env "d" * t)) ^ j := by
      simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkn]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hT := ((Real.hasDerivAt_tan hc0).comp t hL).const_mul (env "b")
    have hP := (hasDerivAt_zpow (j - 1) _ (Or.inr (by omega))).comp t hT
    refine (((hP.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    have e2 : (env "b" * Real.tan (env "c" + env "d" * t)) ^ j =
        (env "b" * Real.tan (env "c" + env "d" * t)) ^ (j - 2) *
          (env "b" * Real.tan (env "c" + env "d" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of_nonneg (env "b" * Real.tan (env "c" + env "d" * t)) (j - 2) 2 (by omega)
      rwa [show j - 2 + ((2 : ℕ) : ℤ) = j by push_cast; ring] at this
    rw [e2, show j - 1 - 1 = j - 2 by ring]
    have hjr : ((j - 1 : ℤ) : _) = env "n" + -1 := by rw [hn]; push_cast; ring
    rw [hjr]
    have hsc := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Real.tan_eq_sin_div_cos]
    generalize (env "b" * (Real.sin (env "c" + env "d" * t) /
      Real.cos (env "c" + env "d" * t))) ^ (j - 2) = Q
    generalize Real.sin (env "c" + env "d" * t) = S at hsc ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hc0 hsc ⊢
    field_simp
    linear_combination (-(env "b" ^ 2 * Q)) * hsc

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.conditions rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "n" + -1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
      (.int 1)))) (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  have hn : env "n" = (j : _) := (intValue?_eq_some_iff _ _).1 hkn
  have hgt : (1 : ℝ) < (env "n").re := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  have hjpos : 1 < j := by
    rw [hn] at hgt
    have h1 : (1 : ℝ) < j := by simpa using hgt
    exact_mod_cast h1
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj2 : ¬ j - 2 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have en2 : intValue? (env "n" + -2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body →
      Complex.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hj0] at h
    exact h
  have hc0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.complex, en2, hj2, hD w hw]
  · filter_upwards [hF] with w hw
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, en1,
      hj1, hd, hn1, hD w hw]
  · simp only [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" * Complex.tan (env "c" + env "d" * t)) ^ (j - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, en2]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result) =
        fun w => env "b" * (env "b" * Complex.tan (env "c" + env "d" * w)) ^ (j - 1) *
            (env "d" * (env "n" + -1))⁻¹ + -env "b" ^ 2 * Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, en1]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body =
        (env "b" * Complex.tan (env "c" + env "d" * t)) ^ j := by
      simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkn]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hT := ((Complex.hasDerivAt_tan hc0).comp t hL).const_mul (env "b")
    have hP := (hasDerivAt_zpow (j - 1) _ (Or.inr (by omega))).comp t hT
    refine (((hP.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    have e2 : (env "b" * Complex.tan (env "c" + env "d" * t)) ^ j =
        (env "b" * Complex.tan (env "c" + env "d" * t)) ^ (j - 2) *
          (env "b" * Complex.tan (env "c" + env "d" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of_nonneg (env "b" * Complex.tan (env "c" + env "d" * t)) (j - 2) 2 (by omega)
      rwa [show j - 2 + ((2 : ℕ) : ℤ) = j by push_cast; ring] at this
    rw [e2, show j - 1 - 1 = j - 2 by ring]
    have hjr : ((j - 1 : ℤ) : _) = env "n" + -1 := by rw [hn]; push_cast; ring
    rw [hjr]
    have hsc := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Complex.tan_eq_sin_div_cos]
    generalize (env "b" * (Complex.sin (env "c" + env "d" * t) /
      Complex.cos (env "c" + env "d" * t))) ^ (j - 2) = Q
    generalize Complex.sin (env "c" + env "d" * t) = S at hsc ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hc0 hsc ⊢
    field_simp
    linear_combination (-(env "b" ^ 2 * Q)) * hsc

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.conditions rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
  have hn2_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "n" + (-1) ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hmpos : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
    have h' : (1 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hm2lt : ¬ m < 2 := by omega
  have hm1lt : ¬ m < 1 := by omega
  have hm1le : ¬ m ≤ 1 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, hn2_0, hn2_1] at h ⊢
    tauto
  · simp only [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) +
        (((2 * env "a") * env "b") * Real.tan ((env "c" + (env "d" * t))))) *
        ((env "a" + (env "b" * Real.tan ((env "c" + (env "d" * t)))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result) =
            fun w => ((env "b" *
            ((env "a" + (env "b" * Real.tan ((env "c" + (env "d" * w)))))) ^ (m - 1)) *
            ((env "d" * (env "n" + (-1))))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.tan ((env "c" + (env "d" * t)))))) ^ (m) := by
      simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisjE : env "a" + env "b" * Real.tan (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 :=
        Or.inr (by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "c") (env "d") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    have eA : (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) ^ m =
        (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) ^ (m - 2) *
        (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) (m -
          2) 2 (Or.inr (by omega))
      rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
    rw [eA, show m - 1 - 1 = m - 2 by ring]
    have hn2_1c : ((m : ℤ) : ℝ) + (-1) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) ^ (m - 2) = P
    generalize Real.tan (env "c" + env "d" * t) = Y
    field_simp
    ring

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.conditions rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
  have hn2_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "n" + (-1) ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hmpos : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (1 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hm2lt : ¬ m < 2 := by omega
  have hm1lt : ¬ m < 1 := by omega
  have hm1le : ¬ m ≤ 1 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body →
      Complex.cos (env "c" + env "d" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, hn2_0,
        hn2_1] at h ⊢
    tauto
  · simp only [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) +
        (((2 * env "a") * env "b") * Complex.tan ((env "c" + (env "d" * t))))) *
        ((env "a" + (env "b" * Complex.tan ((env "c" + (env "d" * t)))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result) =
            fun w => ((env "b" *
            ((env "a" + (env "b" * Complex.tan ((env "c" + (env "d" * w)))))) ^ (m - 1)) *
            ((env "d" * (env "n" + (-1))))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.tan ((env "c" + (env "d" * t)))))) ^ (m) := by
      simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisjE : env "a" + env "b" * Complex.tan (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 :=
        Or.inr (by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "c") (env "d") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    have eA : (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) ^ m =
        (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) ^ (m - 2) *
        (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) (m -
          2) 2 (Or.inr (by omega))
      rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
    rw [eA, show m - 1 - 1 = m - 2 by ring]
    have hn2_1c : ((m : ℤ) : ℂ) + (-1) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) ^ (m - 2) = P
    generalize Complex.tan (env "c" + env "d" * t) = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4311r2` with the condition `d ≠ 0`. -/
def rubi04_03_01_01Rule002TanPowerReductionNondegenerate : CalculusRule :=
  { rubi04_03_01_01Rule002TanPowerReduction with
    id := rubi04_03_01_01Rule002TanPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.1.1 #2: raising `n` by 2. -/
theorem rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule002TanPowerReductionNondegenerate.conditions
      rubi04_03_01_01Rule002TanPowerReductionNondegenerate.body
        rubi04_03_01_01Rule002TanPowerReductionNondegenerate.result
      rubi04_03_01_01Rule002TanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule002TanPowerReductionNondegenerate, rubi04_03_01_01Rule002TanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (c + d * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (c + d * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => b * I.tan (c + d * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (c + d * t)) (n + 1) = P.pow (b * I.tan (c + d * t)) n *
    (b * I.tan (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.tan (c + d * t)) (n + 2) = P.pow (b * I.tan (c + d * t)) n *
    (b * I.tan (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_b : b ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_real : rubi04_03_01_01Rule002TanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_complex : rubi04_03_01_01Rule002TanPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy
  _root_.OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_01Rule008PowerOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_01Rule013PowerOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.1.1 #1: lowering `n` by 2. -/
theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.conditions
      rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body
      rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => b * I.tan (c + d * v)) hb2m.self_of_nhds
    (ht.const_mul _)).const_mul _).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : b * tn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_real : rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_complex : rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

/-- 4.3.1.1 #6: lowering `n` by 1. -/
theorem rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate.body
      rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, ⟨hn1, hn2⟩, -⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

omit [CharZero 𝕜] in
/-- 4.3.1.1 #10: lowering `n` by 2. -/
theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body
      rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

omit [CharZero 𝕜] in
/-- 4.3.1.1 #11: raising `n` by 1. -/
theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.body
      rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hn4 hb20
  grind

theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_01_01Rule005TanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_01_01Rule005TanPowerSubstitution.x rubi04_03_01_01Rule005TanPowerSubstitution.conditions rubi04_03_01_01Rule005TanPowerSubstitution.body rubi04_03_01_01Rule005TanPowerSubstitution.result
      rubi04_03_01_01Rule005TanPowerSubstitution.integrals rubi04_03_01_01Rule005TanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.var (m := "b") (by decide) (by decide)) (.inv K (.var (m
      := "d") (by decide) (by decide)) h0d))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hcos, hcos, 1, env "b", 1, one_ne_zero, h0b, one_ne_zero, by rw [zpow_zero, zpow_zero],
      fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "c") (.app2 .mul (.var "d") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 + (env "b" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    exact MonomialQuotientValue.congr (.div_factor_right (.of_equalValues (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var (by decide)) (by
      decide))) (.pow K (.add_square_var K hy (S.square (m := "b") K (by decide)) q1) (.lit (-1))))
      (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_01_01Rule005TanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule005TanPowerSubstitution .real :=
  rubi04_03_01_01Rule005TanPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_01_01Rule005TanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule005TanPowerSubstitution .complex :=
  rubi04_03_01_01Rule005TanPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution.x rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution.conditions rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution.body rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution.result
      rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution.integrals rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.mul (.int (-1)) (.var (m := "b") (by decide) (by decide)))
      (.inv K (.var (m := "d") (by decide) (by decide)) h0d))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "c" + env "d" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "n") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (-(env "b" ^ 2)), 1, hr0, (neg_ne_zero.2
      (pow_ne_zero 2 h0b)), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0,
      1, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "c") (.app2 .mul (.var "d") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "a" + (((-1 : ℤ) : 𝕜) * (env "b" * I.tan u))) = N.monomial (-1) 1 (-2) 0 :=
      N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination he)
      hq
    have g2 : (env "a" + (env "b" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g2
    exact MonomialQuotientValue.congr (.div_factor_right (.shift_exponent (m := "n") (z := -1) K (.app2 _ (S.var (by decide)) (.expression_to_variable
      (hT.trans hy.symm))) vg2 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "n" + (((-1 : ℤ) : 𝕜) * ((1 :
      ℤ) : 𝕜))) = env "n" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring)))
      (.pow K ⟨⟨trivial, ⟨trivial, trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring) (by ring) (by ring) (by
      ring)

theorem rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution .complex :=
  rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.x rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.conditions rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.body rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.result
      rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.integrals rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.var (m := "b") (by decide) (by decide)) (.inv K (.var (m
      := "d") (by decide) (by decide)) h0d))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hcos, hcos, 1, env "b", 1, one_ne_zero, h0b, one_ne_zero, by rw [zpow_zero, zpow_zero],
      fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "c") (.app2 .mul (.var "d") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 + (env "b" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    exact MonomialQuotientValue.congr (.div_factor_right (.of_equalValues (.pow (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans
      hy.symm))) (S.var (by decide)) (by decide))) (.pow K (.add_square_var K hy (S.square (m := "b")
      K (by decide)) q1) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution .real :=
  rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution .complex :=
  rubi04_03_01_01Rule015PowerOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_01_01Rule009PowerOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule009PowerOfLinearInTanReduction.conditions rubi04_03_01_01Rule009PowerOfLinearInTanReduction.body rubi04_03_01_01Rule009PowerOfLinearInTanReduction.result rubi04_03_01_01Rule009PowerOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_01Rule009PowerOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_01Rule009PowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (c + d * x)) (e := n + -1) (r := P.pow (a + b * I.tan
      (c + d * x)) n * (a + b * I.tan (c + d * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (c + d * x)) (e := n + 1) (r := P.pow (a + b * I.tan
      (c + d * x)) n * (a + b * I.tan (c + d * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : n ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * b * d * n ≠ 0 := by
    rw [show 2 * b * d * n = 2 * b * d * n by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (hn1)
  refine ⟨⟨H4, hp2.1⟩, ⟨⟨⟨⟨H4, H5⟩, hn2⟩, mul_ne_zero (by norm_num) (H1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H4 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (c + d * x)) n * I.tan (c + d * x) ^ 2) / (2 * a *
      (a + b * I.tan (c + d * x)))) hq1 ?_
  have hx1 : a + b * I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize I.tan (c + d * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_01_01Rule009PowerOfLinearInTanReduction_holds_complex : rubi04_03_01_01Rule009PowerOfLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_01_01Rule009PowerOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy_holds_complex_integer_exponents : rubi04_03_01_01Rule001TanPowerReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy, rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy_holds_complex : rubi04_03_01_01Rule001TanPowerReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy, rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy_holds_real : rubi04_03_01_01Rule001TanPowerReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy, rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy_holds_real_integer_exponents : rubi04_03_01_01Rule001TanPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy, rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_01_01Rule012PowerOfLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction, rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction_holds_complex : rubi04_03_01_01Rule012PowerOfLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction, rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction_holds_real : rubi04_03_01_01Rule012PowerOfLinearInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction, rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_01_01Rule012PowerOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction, rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_01_01Rule013PowerOfLinearInTanReduction_holds_complex : rubi04_03_01_01Rule013PowerOfLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction, rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_01_01Rule013PowerOfLinearInTanReduction_holds_real : rubi04_03_01_01Rule013PowerOfLinearInTanReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction, rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_01_01Rule013PowerOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_01_01Rule013PowerOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction, rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule013PowerOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_01_01Rule002TanPowerReduction_holds_complex : rubi04_03_01_01Rule002TanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_01_01Rule002TanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_03_01_01Rule002TanPowerReduction, rubi04_03_01_01Rule002TanPowerReductionNondegenerate]) (by simp)
    rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_01_01Rule002TanPowerReduction_holds_real : rubi04_03_01_01Rule002TanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_01_01Rule002TanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_03_01_01Rule002TanPowerReduction, rubi04_03_01_01Rule002TanPowerReductionNondegenerate]) (by simp)
    rubi04_03_01_01Rule002TanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_01_01Rule006SquareOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_01_01Rule006SquareOfLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_01_01Rule006SquareOfLinearInTanReduction, rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_01_01Rule006SquareOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_01_01Rule006SquareOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_01_01Rule006SquareOfLinearInTanReduction, rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_01_01Rule006SquareOfLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_01_01Rule008PowerOfLinearInTanReduction_holds_complex : rubi04_03_01_01Rule008PowerOfLinearInTanReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule008PowerOfLinearInTanReduction, rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule008PowerOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule008PowerOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate_holds_complex
