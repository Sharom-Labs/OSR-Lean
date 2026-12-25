module

public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules051To074OfSinPowerAndCosPower
public import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules001To026OfSecPowerAndPowerOfLinearInTan
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02_02.Lemmas
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.Tangent
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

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
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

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
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_real_integer_exponents : rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting.Holds .real := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  norm_num [rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting, Defined, eval, FieldInterpretation.real] at h ⊢
  refine ⟨h, ?_⟩
  obtain ⟨m, hm, _⟩ := h.1
  obtain ⟨n, hn, _⟩ := h.2
  simp only [hm, hn]
  linear_combination -((env "a" + env "b" * Real.sin (env "e" + env "f" * env "x")) ^ m) *
    (env "c" + env "d" * Real.sin (env "e" + env "f" * env "x")) ^ n * circle

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int (-1))), (.gt (.int 1) (.var "p")), (.gt (.var "n") (.int 0))] ++ [.ne (.var "b") (.int 0)] }

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int (-1))), (.gt (.int 1) (.var "p")), (.gt (.int 0) (.var "n"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b d _g s _c w v : ℝ) (hb : b ≠ 0) (hL : a+b*s ≠ 0) :
    ((w*(v*(d*s)))*((a+(b*s)))⁻¹) =
      (((d*(b)⁻¹)*(w*v))+((-1)*(((a*d)*(b)⁻¹)*((w*v)*((a+(b*s)))⁻¹)))) := by
  generalize heL : a+b*s = L at hL ⊢
  field_simp [hb, hL]
  subst L
  ring

theorem rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b d _g s _c w v : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) (hL : a+b*s ≠ 0) :
    ((w*v)*((a+(b*s)))⁻¹) =
      (((1*(a)⁻¹)*(w*v))+((-1)*((b*((a*d))⁻¹)*((w*(v*(d*s)))*((a+(b*s)))⁻¹)))) := by
  generalize heL : a+b*s = L at hL ⊢
  field_simp [ha, hd, hL]
  subst L
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  apply Section04_01_02_02.reductionHolds_neg_mul_assoc_second_integral
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.body (rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.result) (.app2 .mul (.int (-1)) (Section04.innerLeftFactorOfSecondSummand rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at guardD
  have repair := guards _ (show rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions.getLast! ∈ rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion,rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion,rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at repair
  norm_num [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hbound := guards _ (show rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[5]! ∈ rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds, Defined, eval, FieldInterpretation.real, hpVal, hnVal] at hbound
  have jn : 0 < n := by exact_mod_cast hbound
  have hnShift : intValue? (env "n" + (-1:ℝ)) = some (n+(-1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep : (env "d" * Real.sin (env "e" + env "f" * t))^n = (env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))*(env "d" * Real.sin (env "e" + env "f" * t))^1 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "d" * Real.sin (env "e" + env "f" * t)) (n+(-1)) 1 (by intro hh; omega) using 1
    norm_num
  have algebra := rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))) repair hl
  norm_num [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow,hp,hn,hnShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep
  and_intros <;> first | (solve | simpa only [nStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)

theorem rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  apply Section04_01_02_02.reductionHolds_neg_mul_assoc_second_integral
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.body (rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.result) (.app2 .mul (.int (-1)) (Section04.innerLeftFactorOfSecondSummand rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at guardD
  have repair := guards _ (show rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions.getLast! ∈ rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion,rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion,rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at repair
  norm_num [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hbound := guards _ (show rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[5]! ∈ rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds, Defined, eval, FieldInterpretation.real, hpVal, hnVal] at hbound
  have jn : n < 0 := by exact_mod_cast hbound
  have dq := nd (by omega)
  have hnShift : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep := Toolkit.real_zpow_add_natCast_of_defined (env "d" * Real.sin (env "e" + env "f" * t)) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have algebra := rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^n) repair dq.1 hl
  norm_num [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow,hp,hn,hnShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep
  and_intros <;> first | (solve | simpa only [nStep,pow_one] using identity) | (solve | tauto)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_applies_somewhere_real : ∃ env t, Toolkit.RealRuleAppliesAt rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate env t ∧ eval .real (Function.update env "x" t) rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then -2 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_applies_somewhere_real : ∃ env t, Toolkit.RealRuleAppliesAt rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate env t ∧ eval .real (Function.update env "x" t) rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then 0 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion_applies_somewhere_real : ∃ env t, Toolkit.RealRuleAppliesAt rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion env t ∧ eval .real (Function.update env "x" t) rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else if s = "n" then 1 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion_applies_somewhere_real : ∃ env t, Toolkit.RealRuleAppliesAt rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion env t ∧ eval .real (Function.update env "x" t) rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else if s = "n" then 0 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_applies_somewhere_real : ∃ env t, Toolkit.RealRuleAppliesAt rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate env t ∧ eval .real (Function.update env "x" t) rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 0 else if s = "n" then 1 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_applies_somewhere_real : ∃ env t, Toolkit.RealRuleAppliesAt rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate env t ∧ eval .real (Function.update env "x" t) rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 0 else if s = "n" then -1 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate_applies_somewhere_real : ∃ env t, Toolkit.RealRuleAppliesAt rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate env t ∧ eval .real (Function.update env "x" t) rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "m" then 3 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansion, rubi04_03_01_02Rule025SecPowerOverLinearInTanExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]

theorem rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion_applies_somewhere_real : ∃ env t, Toolkit.RealRuleAppliesAt rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion env t ∧ eval .real (Function.update env "x" t) rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion.body ≠ 0 := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "m" then -1 else 1
  refine ⟨env,0,⟨?_,Eventually.of_forall fun v => ?_⟩,?_⟩ <;>
    norm_num [rubi04_03_01_02Rule026SecPowerOverLinearInTanExpansion, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, Real.sin_pi_div_four,Real.cos_pi_div_four, Real.tan_pi_div_four]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_of_laws_integer_exponents (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.HoldsIn I := by
  show ReductionHolds I "x" rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.conditions rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.body rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.result rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.cosinePowerTimesLinearInSinePowers (Toolkit.exponentMinusOne "m") (.var "n")) (Toolkit.cosinePowerTimesLinearInSinePowers (Toolkit.exponentMinusOne "m") (Toolkit.exponentPlusOne "n"))
    (Toolkit.linearRemainderAfterDivision "c" "d" "a" "b") (Toolkit.quotientOfVariables "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision])
  norm_num [Condition.Holds, Defined, eval] at hd
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision, Toolkit.cosinePowerTimesLinearInSinePowers, Toolkit.powerPOfGTimesCosine, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision, Toolkit.cosinePowerTimesLinearInSinePowers, Toolkit.powerPOfGTimesCosine, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hn] at h
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision, Toolkit.cosinePowerTimesLinearInSinePowers, Toolkit.powerPOfGTimesCosine, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hp] at h
  have em := (I.toInt?_eq _ _).mp hm
  have pos := hcs (.gt (.var "m") (.int 0)) (by simp [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision])
  have hpos : 0 < m := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, em] using pos)
  norm_num [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision, Toolkit.cosinePowerTimesLinearInSinePowers, Toolkit.powerPOfGTimesCosine, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, hm, hn, hp] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision, Toolkit.cosinePowerTimesLinearInSinePowers, Toolkit.powerPOfGTimesCosine, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentMinusOne, Toolkit.exponentPlusOne, Defined, IsDifferentiable, eval,
    Expr.varList, hm, hn, hp, Toolkit.toInt_sub_one hm, Toolkit.toInt_add_one hn, Toolkit.toInt_neg_one, hd]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ n (by grind), ← Toolkit.zpow_pred_mul_self _ m hpos.ne' (by omega)]
  generalize I.sin (env "e" + env "f" * t) = y
  have eq := Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "c") _ (env "a") (env "b") y hd
  linear_combination (env "g" * I.cos (env "e" + env "f" * t))^p *
    (env "a" + env "b" * y)^(m + -1) * (env "c" + env "d" * y)^n * eq

theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_real_integer_exponents : rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.Holds .real :=
  rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_complex_integer_exponents : rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.Holds .complex :=
  rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:78"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "g", "n", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13124
  description := "RUBI 4.1.2.2 #78"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:78" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#78"

/-- integration.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12663
  description := "RUBI 4.1.2.2 #83"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:83" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#83"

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

theorem rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.conditions rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.body
    rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.result rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1))
      (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.body →
      (n < 0 → env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧
          (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    have h2' : m + 1 < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0 :=
        fun h => h2 (by omega)
    simp [Defined, eval, FieldInterpretation.real, hkn, em1] at h1 h2' ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb2]
  · simp only [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ n *
        (env "a" - env "b" * Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.body =
        Real.cos (env "e" + env "f" * t) ^ 2 *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ n := by
      simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkn, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    have key : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) *
        (env "a" - env "b" * Real.sin (env "e" + env "f" * t)) = env "b" ^ 2 *
        Real.cos (env "e" + env "f" * t) ^ 2 := by
      linear_combination hab - env "b" ^ 2 * hsc
    rw [e1]
    generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ n = P
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = Q
    rw [show Q * (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) * P *
        (env "a" - env "b" * Real.sin (env "e" + env "f" * t)) = P * Q *
        ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) *
        (env "a" - env "b" * Real.sin (env "e" + env "f" * t))) by ring, key]
    have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
    field_simp

theorem rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.conditions rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.body
    rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.result rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hb2 : env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1))
      (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.body →
      (n < 0 → env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧
          (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    have h2' : m + 1 < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0 :=
        fun h => h2 (by omega)
    simp [Defined, eval, FieldInterpretation.complex, hkn, em1] at h1 h2' ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb2]
  · simp only [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ n *
        (env "a" - env "b" * Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkn, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      try ring
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.body =
        Complex.cos (env "e" + env "f" * t) ^ 2 *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ n := by
      simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, hkn, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have e1 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ ((hD t hF.self_of_nhds).2 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hsc := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    have key : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) *
        (env "a" - env "b" * Complex.sin (env "e" + env "f" * t)) = env "b" ^ 2 *
        Complex.cos (env "e" + env "f" * t) ^ 2 := by
      linear_combination hab - env "b" ^ 2 * hsc
    rw [e1]
    generalize (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ n = P
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = Q
    rw [show Q * (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) * P *
        (env "a" - env "b" * Complex.sin (env "e" + env "f" * t)) = P * Q *
        ((env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) *
        (env "a" - env "b" * Complex.sin (env "e" + env "f" * t))) by ring, key]
    have hb : env "b" ≠ 0 := fun h => hb2 (by rw [h]; ring)
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.conditions rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body
    rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkp] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkp, hkkn] at h
  have enp1 : intValue? (env "n" + 1) = some (kn + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have ho0 : kn + 1 < 0 → kn < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body →
      (kp < 0 → env "g" * Real.cos (env "e" + env "f" * w) ≠ 0) ∧
          (kn < 0 → env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkp, hkkn, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkkp, hkkn, enp1, Toolkit.intValue_real_two] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · simp only [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * Real.cos (env "e" + env "f" * t)) ^ kp *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ (kn + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkkp, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * Real.cos (env "e" + env "f" * t)) ^ kp *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ kn *
        (env "a" ^ 2 + env "b" ^ 2 * (Real.sin (env "e" + env "f" * t)) ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkkp, hkkn, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result) = fun w => 2 * env "a" * env "b" * (env "d")⁻¹ *
            Φ "I1" w + 1 * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body =
        (env "g" * Real.cos (env "e" + env "f" * t)) ^ kp *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ kn *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ 2 := by
      simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, eval, FieldInterpretation.real, hkkp, hkkn, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hS0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "d" * Real.sin (env "e" + env "f" * t)) ^ (kn + 1) =
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ (kn) *
        (env "d" * Real.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "d" *
          Real.sin (env "e" + env "f" *
          t)) (kn) 1 ((by by_cases hk : kn < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "g" * Real.cos (env "e" + env "f" * t)) ^ kp = G0
    generalize (env "d" * Real.sin (env "e" + env "f" * t)) ^ kn = G1
    field_simp
    ring

theorem rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.conditions rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body
    rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkp] at h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkp, hkkn] at h
  have enp1 : intValue? (env "n" + 1) = some (kn + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkn]; push_cast; ring)
  have ho0 : kn + 1 < 0 → kn < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body →
      (kp < 0 → env "g" * Complex.cos (env "e" + env "f" * w) ≠ 0) ∧
          (kn < 0 → env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkp, hkkn, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkkp, hkkn, enp1, Toolkit.intValue_complex_two] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · simp only [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "g" * Complex.cos (env "e" + env "f" * t)) ^ kp *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (kn + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkkp, enp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "g" * Complex.cos (env "e" + env "f" * t)) ^ kp *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ kn *
        (env "a" ^ 2 + env "b" ^ 2 * (Complex.sin (env "e" + env "f" * t)) ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkkp, hkkn, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result) = fun w => 2 * env "a" * env "b" * (env "d")⁻¹ *
            Φ "I1" w + 1 * Φ "I2" w := by
      funext w
      simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body =
        (env "g" * Complex.cos (env "e" + env "f" * t)) ^ kp *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ kn *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ 2 := by
      simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, eval, FieldInterpretation.complex, hkkp, hkkn, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hS0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (kn + 1) =
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ (kn) *
        (env "d" * Complex.sin (env "e" + env "f" * t)) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "d" *
          Complex.sin (env "e" + env "f" *
          t)) (kn) 1 ((by by_cases hk : kn < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show kn + ((1 : ℕ) : ℤ) = kn + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "g" * Complex.cos (env "e" + env "f" * t)) ^ kp = G0
    generalize (env "d" * Complex.sin (env "e" + env "f" * t)) ^ kn = G1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.2 #92: rewriting as the same integral. -/
theorem rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated.conditions
      rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated.body rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated.result
      rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_real : rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_complex : rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule095CosPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule039CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution
  _root_.OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.2 #78: splitting into two integrals. -/
theorem rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.body
      rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add h2).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hb10 hb20
  grind

theorem rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

omit [CharZero 𝕜] in
/-- 4.1.2.2 #79: splitting into two integrals. -/
theorem rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.body
      rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, -, -, -, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hb10 hb20 hb30
  grind

theorem rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.2 #80: splitting into two integrals. -/
theorem rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.body
      rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, -, -, -, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize P.pow (d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : d * sn = z2 at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  clear hn1 hn2 hg1 hb10 hb20 hb30
  grind

theorem rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.2 #83: raising `m` by 1. -/
theorem rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.conditions
      rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.body
      rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.result rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1 hz2
    clear hn1 hg1 hb10 hb20
    grind
  · field_simp
    subst hz1 hz2
    clear hn1 hg1 hb10 hb20
    grind

theorem rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_real : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_complex : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.2 #92: rewriting as another integral. -/
theorem rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting.body
      rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, -, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hb10 hb20
  grind

theorem rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule092CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.2 #87: splitting into two integrals. -/
theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.conditions
      rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.body rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.result
      rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.cosinePowerTimesLinearInSinePowers,
    Toolkit.powerPOfGTimesCosine, Toolkit.exponentPlusOne, Toolkit.exponentMinusOne,
    Toolkit.linearRemainderCombinationOfIntegrals, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.linearExpression, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hi1, hn1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W4 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hb1_g : g ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_real : rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_complex : rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : ∃ k : ℤ, env "p" * 2⁻¹ = k := by
      simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
        (List.mem_of_getElem? (i := 1) rfl))
    have hm : ∃ k : ℤ, env "m" = k := RealRule.exists_int_eval_eq_of_condition (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    refine ⟨fun σ => env "a" ^ env "m" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v),
      fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1.elim (fun h => h.ne') fun h => h.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.one_add_sin_pos_and_one_sub_sin_pos hc hsc
    have r := RealRule.sqrt_mul_sqrt_eq_abs u₁ u₃
    have r₀ : √(1 + Real.sin (env "e" + env "f" * v)) * √(1 + -1 * Real.sin (env "e" + env "f" * v))
      ≠ 0 := r ▸ hc'.ne'
    obtain ⟨w₁, w₂, w₃⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc ha₀ hq
    have t₁ := Real.sqrt_pos.2 w₁
    have t₂ := Real.sqrt_pos.2 w₂
    have t := RealRule.sqrt_mul_sqrt_eq_abs w₁ w₃
    have t₃ := Real.mul_self_sqrt w₁.le
    have eX : env "a" + env "b" * Real.sin (env "e" + env "f" * v) = env "a" * (1 + env "b" * (env
      "a")⁻¹ * Real.sin (env "e" + env "f" * v)) := by field_simp
    have a₁ : 0 < env "a" ∨ env "a" ≠ 0 ∧ ∃ k : ℤ, env "m" = k := .inr ⟨ha₀, hm⟩
    have a₂ := RealRule.rpow_ne_zero (.inl hm) ha₀
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide), hE "m" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "f"), r]
      generalize env "a" ^ env "m" = N at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · rw [RealRule.rpow_even hp, eX, RealRule.mul_rpow_of_int_exponent hm, RealRule.rpow_add_half_mul_rpow_half_eq_abs w₁ w₂ hc w₃]
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(M * T) * s₂

theorem rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : ∃ k : ℤ, env "p" * 2⁻¹ = k := by
      simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
        (List.mem_of_getElem? (i := 1) rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_exists_int_of_nint_condition (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    refine ⟨fun σ => (env "a" ^ (env "p" + -1 * 2) * env "f" * env "a")⁻¹ * σ, fun v => Real.sin
      (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1.elim (fun h => h.ne') fun h => h.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.1.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    have p₃ : env "a" ^ (env "p" + -1 * 2) = env "a" ^ env "p" * (env "a" ^ 2)⁻¹ := by
      rw [neg_one_mul, ← sub_eq_add_neg, Real.rpow_sub ha, Real.rpow_two, div_eq_mul_inv]
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    rw [s₀, show env "m" + env "p" * 2⁻¹ + -1 * 2⁻¹ = env "m" + (env "p" + -1) * 2⁻¹ by ring, show
      env "p" * 2⁻¹ + -1 * 2⁻¹ = (env "p" + -1) * 2⁻¹ by ring]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "p" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "a" ^ (env "p" + -1 * 2) * env "f"), t, p₃]
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · rw [RealRule.rpow_even hp, p₃, RealRule.rpow_add_half_mul_rpow_half_eq_abs x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(M * T) * s₂

theorem rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hg₀ : env "g" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "g") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hm : ∃ k : ℤ, env "m" = k := RealRule.exists_int_eval_eq_of_condition (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "a" ^ env "m" * env "g" * (env "g" * σ) ^ (env "p" + -1) * (env "f")⁻¹, fun
      v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule090CosPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul (hF.1.1.elim (fun h =>
      h.ne') fun h => h.1)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.one_add_sin_pos_and_one_sub_sin_pos hc hsc
    have r := RealRule.sqrt_mul_sqrt_eq_abs u₁ u₃
    have r₀ : √(1 + Real.sin (env "e" + env "f" * v)) * √(1 + -1 * Real.sin (env "e" + env "f" * v))
      ≠ 0 := r ▸ hc'.ne'
    obtain ⟨w₁, w₂, w₃⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc ha₀ hq
    have t₁ := Real.sqrt_pos.2 w₁
    have t₂ := Real.sqrt_pos.2 w₂
    have t := RealRule.sqrt_mul_sqrt_eq_abs w₁ w₃
    have t₃ := Real.mul_self_sqrt w₁.le
    obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := RealRule.rpow_mul_of_eq_sign_mul_abs hg₀ hc s₁ s₃ hF.1.1
    have eX : env "a" + env "b" * Real.sin (env "e" + env "f" * v) = env "a" * (1 + env "b" * (env
      "a")⁻¹ * Real.sin (env "e" + env "f" * v)) := by field_simp
    have a₁ : 0 < env "a" ∨ env "a" ≠ 0 ∧ ∃ k : ℤ, env "m" = k := .inr ⟨ha₀, hm⟩
    have a₂ := RealRule.rpow_ne_zero (.inl hm) ha₀
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide), hE "g" (by decide) (by decide), hE "m" (by decide) (by decide), hE "p" (by decide)
      (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [q₂, q₄, mul_assoc (env "f"), RealRule.rpow_half_sub_one u₁ u₂ hc u₃]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      field_simp
    · rw [q₀, q₄, eX, RealRule.mul_rpow_of_int_exponent hm, RealRule.rpow_add_half_mul_rpow_half_eq_abs w₁ w₂ hc w₃]
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      skip

theorem rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hg₀ : env "g" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "g") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_exists_int_of_nint_condition (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "g" * (env "g" * σ) ^ (env "p" + -1) * (env "f" * (env "a" ^ env "p" * (env
      "a")⁻¹))⁻¹, fun v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul (hF.1.1.elim (fun h =>
      h.ne') fun h => h.1)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.1.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := RealRule.rpow_mul_of_eq_sign_mul_abs hg₀ hc s₁ s₃ hF.1.1
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide), hE "p" (by decide)
      (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [q₂, q₄, mul_assoc (env "f"), RealRule.rpow_half_sub_one x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      field_simp
    · rw [q₀, q₄, RealRule.rpow_add_half_mul_rpow_half_eq_abs x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      skip

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion.conditions rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion.body rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion.result rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨H1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, ⟨k3, hi2⟩, Ho1, Ho2, -, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : p = (k3 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := (k3 : 𝕜) / 2 + -1 * 2) (r := P.pow
      (g * I.cos (e + f * x)) ((k3 : 𝕜) / 2) * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 + 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x)) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 1 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1) (r := (a + b * I.sin
      (e + f * x)) ^ k1 * (a + b * I.sin (e + f * x))) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 2) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x)) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨hp2.1, H9⟩, hp3.1⟩, ⟨⟨hp2.1, hp4.1⟩, hp3.1⟩, ⟨hp2.1, hp5.1⟩, hp1.1⟩, ⟨⟨H6, mul_ne_zero
      (pow_ne_zero _ (H6)) (H4)⟩, mul_ne_zero (pow_ne_zero _ (H6)) (pow_ne_zero _ (H4))⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (g * I.cos (e + f * x)) ((k3 : 𝕜) / 2) * P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (a + b * I.sin (e + f * x)) ^ k1)) / I.cos (e + f * x) ^ 2)
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) ((k3 : 𝕜) / 2) = X3 at *
  generalize P.pow (d * X2) ((k2 : 𝕜) / 2) = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  field_simp
  ring

theorem rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion_holds_real : rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_02Rule083CosPowerTimesSinPowerTimesPowerOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "n" = n, env "p" = p at *
  have hpm : p = -2 * m := by
    have h : 2 * m + p = 0 := by tauto
    linear_combination h
  subst hpm
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, -⟩, hq2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (-(2 * k1)) = ((I.cos (e + f * x) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.pow.ne_zero _ _ H9) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (e + f * x)) (e := -2 * (k1 : 𝕜)) (r := ((I.cos
      (e + f * x) ^ k1) ^ 2)⁻¹) (-(2 * k1)) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz2 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2) (2 * k1) (H3)
      (by push_cast; ring) (hz2)
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k1)⁻¹) k1 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H3)) (pow_ne_zero _
      ((L.pow.ne_zero _ _ H9)))) (inv_ne_zero ((L.pow.ne_zero _ _ H10))))
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H11, hp4.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H3)))
      (pow_ne_zero _ ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H10))))⟩, hp3.1, ?_⟩
  have hx2 : (a + b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (c + d * X2) n = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize a ^ k1 = X6 at *
  field_simp <;> ring

theorem rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := rubi04_01_02_02Rule084CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (rfl)
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : g ^ (-(2 * k1)) = ((g ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-2) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a * g⁻¹) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * ((g ^ k1) ^ 2)⁻¹)
      (2 * k1) (mul_ne_zero (H4) (inv_ne_zero (H1)))
      (by push_cast; ring) (by
      rw [show a * g⁻¹ = a * g ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, ← zpow_mul g, show (-1 : ℤ) *
            (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination g * h)
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * I.cos (e + f * x)) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + p) (r := P.pow (g * I.cos
      (e + f * x)) p * ((I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2)) 1 (2 * k1) H10 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn2 : a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ ≠ 0 := by
    rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = (a ^ 2 * I.cos
        (e + f * x) ^ 2) / ((a + b * I.sin (e + f * x))) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ H4) (pow_ne_zero _ hn1)) ((L.pow.ne_zero _ _ H11))
  have hz5 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k1)⁻¹) k1 (hn2)
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz3, hz5])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp3.1, H12⟩, hp4.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H4)))
      (pow_ne_zero _ ((zpow_ne_zero k1 hn1)))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H11))))⟩, ⟨H1, hp2.1⟩, ?_⟩
  have hx2 : (a + b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (c + d * X2) n = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize a ^ k1 = X6 at *
  generalize g ^ k1 = X7 at *
  generalize X1 ^ k1 = X8 at *
  field_simp <;> ring

theorem rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion, rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion, rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion_holds_real : rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion, rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion, rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_complex_integer_exponents : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting, rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting, rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting, rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting_holds_real_integer_exponents : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting, rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate_holds_real_integer_exponents
