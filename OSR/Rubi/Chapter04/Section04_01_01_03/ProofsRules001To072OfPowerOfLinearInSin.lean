module

public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules001To025OfCosPowerAndTwoPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules051To074OfSinPowerAndCosPower
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules001To024
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules001To018
public import OSR.Toolkit.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_real_integer_exponents : rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.Holds .real := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  have ht : Real.tan (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.real] at h
    tauto
  have hn : Real.sin (env "e" + env "f" * env "x") ≠ 0 := by
    contrapose! ht
    simp [Real.tan_eq_sin_div_cos, ht]
  have hc : Real.cos (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.real] at h
    tauto
  have ex : ((Real.tan (env "e" + env "f" * env "x"))^2)⁻¹ = (1 + -(Real.sin (env "e" + env "f" * env "x"))^2) * ((Real.sin (env "e" + env "f" * env "x"))^2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc,hn]
    linear_combination circle
  norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.real, hn, ht, hc] at h ⊢
  exact ⟨h, by rw [mul_assoc, ← ex]⟩

theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_complex_integer_exponents : rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.Holds .complex := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have circle := Complex.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  have ht : Complex.tan (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.complex] at h
    tauto
  have hn : Complex.sin (env "e" + env "f" * env "x") ≠ 0 := by
    contrapose! ht
    simp [Complex.tan_eq_sin_div_cos, ht]
  have hc : Complex.cos (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.complex] at h
    tauto
  have ex : ((Complex.tan (env "e" + env "f" * env "x"))^2)⁻¹ = (1 + -(Complex.sin (env "e" + env "f" * env "x"))^2) * ((Complex.sin (env "e" + env "f" * env "x"))^2)⁻¹ := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hc,hn]
    linear_combination circle
  norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.complex, hn, ht, hc] at h ⊢
  exact ⟨h, by rw [mul_assoc, ← ex]⟩

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion with
  id := rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.int (-1)) (.var "p"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus

theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b g s c w : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (hg : g ≠ 0) (hl : a+b*s ≠ 0) (circle : c^2=1-s^2) :
  (w*((a+(b*s)))⁻¹) =
  ((((1*(a)⁻¹)*(w*((c^2))⁻¹))+((-1)*((b*(((a^2)*g))⁻¹)*((w*(g*(s/c)))*(c)⁻¹))))+((-1)*((((a^2)+((-1)*(b^2)))*(((a^2)*(g^2)))⁻¹)*((w*(g*(s/c))^2)*((a+(b*s)))⁻¹)))) := by
  generalize hL : a+b*s = L at hl ⊢
  field_simp [ha,hc,hg,hl]
  subst L
  ring_nf
  simp [circle]
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  apply Section04_01.three_integral_expansion_holds_real rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.body (rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.integrals[0]!).2 (rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.integrals[1]!).2 (rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.integrals[2]!).2 (Section04_01.leftFactorsOfThreeSummands rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.result).1 (Section04_01.leftFactorsOfThreeSummands rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.result).2.1 (Section04_01.leftFactorsOfThreeSummands rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.result).2.2 (by decide) (by decide) (by decide)
  intro env guards t
  dsimp only
  intro source
  have guardD := guards _ (show rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.conditions[0]! ∈ rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at guardD
  have repair := guards _ (show rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.conditions.getLast! ∈ rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real] at repair
  norm_num [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨hc,p,hp,pd⟩,hl⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hpbound := guards _ (show rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.conditions[2]! ∈ rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real,hpVal] at hpbound
  have jp : p < -1 := by exact_mod_cast hpbound
  have gp := pd (by omega)
  have hpShift1 : intValue? (env "p" + (1:ℝ)) = some (p+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep1 := Toolkit.real_zpow_add_natCast_of_defined (env "g" * (Real.tan (env "e" + env "f" * t))) p 1 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have hpShift2 : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 := Toolkit.real_zpow_add_natCast_of_defined (env "g" * (Real.tan (env "e" + env "f" * t))) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have identity := rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.tan (env "e" + env "f" * t)))^p) repair hc gp.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)])
  rw [←Real.tan_eq_sin_div_cos] at identity
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep1 pStep2
  norm_num [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow,hp,hpShift1,hpShift2]
  and_intros <;> first | (solve | simpa only [pStep1,pStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -1 else if s = "n" then 0 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then -2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else if s = "n" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]

theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]

theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

/-- Real parameters that exclude the extra sine pole on the original domain. -/
def rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion with
  id := rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1))] ++
    [.or (.eq (.var "a") (.int 0)) (.eq (.var "f") (.int 0)),
     .or (.eq (.var "a") (.int 0)) (.ne (.app1 .sin (.var "e")) (.int 0))] }

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "p" then 2 else if s = "b" then 0 else 1
  have hc : Real.cos (Real.pi/4)≠0 := by rw [Real.cos_pi_div_four]; positivity
  have hs : Real.sin (Real.pi/4)≠0 := by rw [Real.sin_pi_div_four]; positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,env,Condition.Holds,Defined,eval,FieldInterpretation.real,hc,hs]
  · filter_upwards with z
    norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,env,Condition.Holds,Defined,eval,FieldInterpretation.real,hc,hs]
  · norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,env,Condition.Holds,Defined,eval,FieldInterpretation.real,hc,hs]

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hp : intValue? (env "p") with _ | p
  · have H := source.self_of_nhds
    simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,hp] at H
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have i1 : intValue? (env "p" + -1) = some (p+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have i2 : intValue? (env "p" + -2) = some (p+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have delta := gs _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions[0]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at delta
  have gt := gs _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions[2]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at gt
  have g0 := gs _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions[3]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions[4]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1

  have bound : 1<p := by rw [ep] at gt;exact_mod_cast gt
  have pc (z:ℝ) (src:Defined FieldInterpretation.real (Function.update env "x" z) rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.body) :
      Real.sin (env "e"+env "f"*z)≠0 := by
    norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,hp] at src
    rcases g0 with za | zf
    · intro h
      simp [za,h] at src
    · rcases g1 with za | hs
      · intro h
        simp [za,h] at src
      · simpa [zf] using hs
  have domain := source.self_of_nhds
  have hs := pc t domain
  norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,hp] at domain
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl <;> filter_upwards [source] with z hz <;> have si := pc z hz <;>
      norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,hp,i1,i2,si] at hz ⊢ <;> grind
  · filter_upwards with z
    norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,delta]
  · have d1 := slopes _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.integrals[0]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.integrals by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
    have d2 := slopes _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.integrals[1]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.integrals by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])
    have d3 := slopes _ (show rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.integrals[2]! ∈ rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.integrals by simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion])

    norm_num [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate,rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion,eval,FieldInterpretation.real,assignmentWithIntegralValues,hp,i1,i2,-mul_inv_rev] at d1 d2 d3 ⊢
    let V := env "a"^2 + -(env "b"^2)
    let S := Real.sin (env "e"+env "f"*t)
    let C := Real.cos (env "e"+env "f"*t)
    let Y := env "g"*Real.tan (env "e"+env "f"*t)
    have h1 : Y ^ (p+(-1))=Y^(p+(-2))*Y := by
      exact (congrArg (fun k:ℤ=>Y^k) (show p+(-1)=(p+(-2))+1 by omega)).trans (Toolkit.zpow_succ_eq_mul Y _ (by omega))
    have h2 : Y^p=Y^(p+(-1))*Y := by
      exact (congrArg (fun k:ℤ=>Y^k) (show p=(p+(-1))+1 by omega)).trans (Toolkit.zpow_succ_eq_mul Y _ (by omega))
    have D := ((d1.const_mul (env "a"*V⁻¹)).sub (d2.const_mul (env "b"*env "g"*V⁻¹))).sub (d3.const_mul (env "a"^2*env "g"^2*V⁻¹))
    convert D using 1
    · dsimp [Y] at h1 h2
      rw [h2,h1]
      dsimp [V]
      rw [Real.tan_eq_sin_div_cos]
      have h := Toolkit.tan_sq_div_linear_sine_decomposition (env "a") (env "b") (env "g") S C ((env "g"*(S/C))^(p+(-2))) (by simpa [sub_eq_add_neg] using delta)
        hs (by dsimp [C];tauto) (by dsimp [S];tauto) (Real.sin_sq_add_cos_sq _)
      simpa only [S,C,sub_eq_add_neg] using h.symm

/-- Real native powers on the positive chart, including the fractional cases
1<p<2 that are excluded by the current interpreter. -/
theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_result_hasDerivAt_integrand_real (a b g p z t:ℝ) (P Q R:ℝ → ℝ)
    (delta:a^2-b^2≠0) (hs:Real.sin z≠0) (hc:Real.cos z≠0)
    (hv:a+b*Real.sin z≠0) (base:0<g*Real.tan z)
    (one:HasDerivAt P ((g*Real.tan z)^p*(Real.sin z^2)⁻¹) t)
    (two:HasDerivAt Q ((g*Real.tan z)^(p-1)*(Real.cos z)⁻¹) t)
    (three:HasDerivAt R ((g*Real.tan z)^(p-2)*(a+b*Real.sin z)⁻¹) t) :
    HasDerivAt (fun x=>a*(a^2-b^2)⁻¹*P x-b*g*(a^2-b^2)⁻¹*Q x-a^2*g^2*(a^2-b^2)⁻¹*R x)
      ((g*Real.tan z)^p*(a+b*Real.sin z)⁻¹) t := by
  let X := g*Real.tan z
  have p1 : X^(p-1)=X^(p-2)*X := by
    conv_lhs => rw [show p-1=(p-2)+1 by ring,Real.rpow_add base,Real.rpow_one]
  have p2 : X^p=X^(p-1)*X := by
    conv_lhs => rw [show p=(p-1)+1 by ring,Real.rpow_add base,Real.rpow_one]
  apply (((one.const_mul _).sub (two.const_mul _)).sub (three.const_mul _)).congr_deriv
  dsimp [X] at p1 p2
  rw [p2,p1,Real.tan_eq_sin_div_cos]
  exact Toolkit.tan_sq_div_linear_sine_decomposition a b g (Real.sin z) (Real.cos z) _ delta hs hc hv (Real.sin_sq_add_cos_sq _)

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "g")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "e", "f", "g", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.var "g")) (.int 0)]
  priority := 12898
  description := "RUBI 4.1.1.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:1" "4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m#1"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.body (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "g")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have idx0 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)

  have guard0 := hcs (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate])
  norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard0
  have guard1 := hcs (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate])
  norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard1
  have guard2 := hcs (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate])
  norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard2
  have intGuard1 : (p : ℤ) ≠ -1 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at h0
  repeat' casesm* _ ∧ _
  have a_nonzero : env "a" ≠ 0 := by
    intro ha
    rw [ha] at guard0
    simp at guard0
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "g" * (Real.tan (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ p := by nextDom
  have power0_1 : (env "g" * (Real.tan (env "e" + (env "f" * t))))^(p + (1)) = (env "g" * (Real.tan (env "e" + (env "f" * t))))^p * (env "g" * (Real.tan (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.tan (env "e" + (env "f" * t))))^exponent)
      (show (p + (1)) = p+(1:ℕ) by omega)).trans (zpow_add_int (env "g" * (Real.tan (env "e" + (env "f" * t)))) p 1 dom0)
  try simp only [power0_1]
  generalize (env "g" * (Real.tan (env "e" + (env "f" * t))))^p = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section04_01_01_03.conditionANonzeroOrMZero : Condition := .or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0))

def rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate : CalculusRule :=
  { rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting with
    id := rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .eq (.var "p") (.app2 .mul (.int 2) (.var "m"))] ++ [Section04_01_01_03.conditionANonzeroOrMZero] }

theorem Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity {K : Type} [Field K] (a b S C : K) (k : ℤ)
    (h : a^2-b^2=0) (circle : S^2+C^2=1) (ha : a ≠ 0) (hc : C ≠ 0) :
    a + -(b*S) ≠ 0 ∧
     (S/C)^(2*k) * (a+b*S)^k = a^(2*k) * (S^(2*k) * ((a+ -(b*S))^k)⁻¹) := by
  have prod : (a+b*S)*(a+ -(b*S)) = a^2*C^2 := by grobner
  have nz : a+ -(b*S) ≠ 0 := by intro hz; rw [hz,mul_zero] at prod; exact (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc)) prod.symm
  refine ⟨nz,?_⟩
  have base : (S/C)^2*(a+b*S) = a^2*(S^2*(a+ -(b*S))⁻¹) := by
    generalize hq : a + -(b*S) = Q at nz prod ⊢
    field_simp [hc,nz]
    grobner
  have eq := congrArg (fun y : K => y^k) base
  simpa only [zpow_mul, zpow_ofNat, mul_zpow, inv_zpow] using eq

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.Holds .complex := by
  apply SymbolicDerivative.scaled_rewriting_holds_with_definedness rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.body (rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.integrals[0]!).2 (.pow (.var "a") (.var "p")) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[0]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have g1 := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[1]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have gp := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[3]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have ga := guards Section04_01_01_03.conditionANonzeroOrMZero (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate])
  normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.complex] at g0 g1 gp ga
  obtain ⟨k,hk⟩ := g1
  have cast := (intValue?_eq_some_iff _ _).mp hk
  have ip : intValue? (env "p") = some (2*k) := (intValue?_eq_some_iff _ _).2 (by rw [gp,cast]; push_cast; ring)
  have ga' : env "a" ≠ 0 ∨ k = 0 := ga.imp_right (fun hz => by rw [hz] at cast; exact_mod_cast cast.symm)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.complex,ip]
    rcases ga' with ha | rfl
    · exact fun _ => ha
    · simp
  · filter_upwards [source] with z hz
    normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.complex,ip,hk,Complex.tan_eq_sin_div_cos] at hz ⊢
    rcases ga' with ha | rfl
    · have h := Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity (env "a") (env "b") _ _ k (by linear_combination g0) (Complex.sin_sq_add_cos_sq _) ha hz.1.1
      have hnz := zpow_ne_zero k h.1
      grind
    · simp
  · have hx := source.self_of_nhds
    normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.complex,ip,hk,Complex.tan_eq_sin_div_cos] at hx ⊢
    rcases ga' with ha | rfl
    · exact (Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity (env "a") (env "b") _ _ k (by linear_combination g0) (Complex.sin_sq_add_cos_sq _) ha hx.1.1).2
    · simp

theorem rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.Holds .real := by
  apply SymbolicDerivative.scaled_rewriting_holds_with_definedness rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.body (rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.integrals[0]!).2 (.pow (.var "a") (.var "p")) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[0]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have g1 := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[1]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have gp := guards _ (show rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.conditions[3]! ∈ rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate.conditions by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
  have ga := guards Section04_01_01_03.conditionANonzeroOrMZero (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate])
  normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.real] at g0 g1 gp ga
  obtain ⟨k,hk⟩ := g1
  have cast := (intValue?_eq_some_iff _ _).mp hk
  have ip : intValue? (env "p") = some (2*k) := (intValue?_eq_some_iff _ _).2 (by rw [gp,cast]; push_cast; ring)
  have ga' : env "a" ≠ 0 ∨ k = 0 := ga.imp_right (fun hz => by rw [hz] at cast; exact_mod_cast cast.symm)
  refine ⟨?_,?_,?_⟩
  · normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.real,ip]
    rcases ga' with ha | rfl
    · exact fun _ => ha
    · simp
  · filter_upwards [source] with z hz
    normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.real,ip,hk,Real.tan_eq_sin_div_cos] at hz ⊢
    rcases ga' with ha | rfl
    · have h := Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity (env "a") (env "b") _ _ k (by linear_combination g0) (Real.sin_sq_add_cos_sq _) ha hz.1.1
      have hnz := zpow_ne_zero k h.1
      grind
    · simp
  · have hx := source.self_of_nhds
    normalise [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate,rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting,Section04_01_01_03.conditionANonzeroOrMZero, Condition.Holds, Defined, eval, FieldInterpretation.real,ip,hk,Real.tan_eq_sin_div_cos] at hx ⊢
    rcases ga' with ha | rfl
    · exact (Section04_01_01_03.tangent_power_mul_sine_binomial_power_identity (env "a") (env "b") _ _ k (by linear_combination g0) (Real.sin_sq_add_cos_sq _) ha hx.1.1).2
    · simp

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.1.3 #5: rewriting as the same integral. -/
theorem rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.conditions
      rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.body rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.result
      rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_real : rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_complex : rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule005TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.1.3 #17: rewriting as the same integral. -/
theorem rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.conditions
      rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.body rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.result
      rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_real : rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_complex : rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.3 #1: splitting into two integrals. -/
theorem rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions
      rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.body
      rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hb9 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (e + f * x) := hb2.mono fun x h =>
    tri.2.2.2.1 _ fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz3
    clear hn1 hn2 hn3 hg1 hb20 hb30 hb2c tri hc0 hs0
    grind
  · field_simp
    subst hz3
    clear hn1 hn2 hn3 hg1 hb20 hb30 hb2c tri hc0 hs0
    grind

theorem rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients

/-- 4.1.1.3 #9: splitting into two integrals. -/
theorem rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion.conditions rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion.body
      rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion.result rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hE : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) ^ 4 = 0 ∨
      P.powDefined (I.cos (e + f * x) ^ 4) (-1) :=
    hb1.mono fun x h => Or.inl (pow_ne_zero 4 (tri.2.2.2.2 _ h))
  have hc0 := tri.2.2.2.2 _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (h1.add (h2.neg)).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  field_simp
  subst hz2
  clear hb20 tri
  grind

theorem rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion_holds_real : rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion_holds_complex : rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- 4.1.1.3 #12: splitting into two integrals. -/
theorem rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.conditions rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.body
      rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.result rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hE1 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 3 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 3)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  have hE2 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 4 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 4)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 hl1 tri hc0 hs0
    grind
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 hl1 tri hc0 hs0
    grind

theorem rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_real : rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_complex : rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.1.3 #18: rewriting as another integral. -/
theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.conditions rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.body
      rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.result rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hE1 : ∀ᶠ x in 𝓝 t, ¬I.sin (e + f * x) ^ 2 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 2) (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hb10 hb30 tri hc0 hs0
  grind

theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_real : rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_complex : rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- 4.1.1.3 #23: splitting into three integrals. -/
theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (cs : List Condition) (hcs : ∀ env, (∀ k ∈ cs, ConditionHoldsWithPowers I P env k) →
      ¬env "a" ^ 2 + -env "b" ^ 2 = 0 ∧ I.lt 1 (env "p")) :
    ReductionHoldsForAllExponents I P "x" cs rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.body rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.result rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.integrals := by
  intro env hk t hF
  replace hcs := hcs env hk
  clear hk
  simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hl1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hr : ∀ᶠ x in 𝓝 t, ¬I.sin (e + f * x) ^ 2 = 0 ∨
      P.powDefined (I.sin (e + f * x) ^ 2) (-1) := hb2.mono fun x h => Or.inl (pow_ne_zero 2
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h']))
  have hr' : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) = 0 ∨
      P.powDefined (I.cos (e + f * x)) (-1) := hb2.mono fun x h => Or.inl
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hb20 hb30 hb2c hl1 tri hc0 hs0
  grind

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerDerivativeLaws.real
      simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      tauto

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerDerivativeLaws.complex
      simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      tauto

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_real : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerDerivativeLaws.real
      simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      tauto

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_complex : rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one _ fun env h => by
      have K := PowerDerivativeLaws.complex
      simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
      tauto

/-- 4.1.1.3 #24: splitting into three integrals. -/
theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.body
      rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.result rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, hl1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  have hr : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) ^ 2 = 0 ∨
      P.powDefined (I.cos (e + f * x) ^ 2) (-1) := hb2.mono fun x h => Or.inl (pow_ne_zero 2
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h']))
  have hr' : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) = 0 ∨
      P.powDefined (I.cos (e + f * x)) (-1) := hb2.mono fun x h => Or.inl
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hn2 hg1 hg2 hg3 hb20 hb30 hb2c hl1 tri hc0 hs0
  grind

theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- #10: at `a = b = e = 1`, `f = 0` the integrand is a constant, but the result divides by `f`. -/
theorem rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction_not_holds_real :
    ¬rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then 0 else if s = "m" then -(3 * 2⁻¹) else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env]
    exact ⟨⟨-2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, by norm_num⟩
  have ht1 : Real.tan 1 ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos
    (by linarith [Real.pi_gt_three])).ne'
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.body := by
    simp [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env,
      Function.update]
    exact ⟨Or.inl (by linarith), ⟨hc1.ne', Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.integrals, i.2 = J := by simp
    [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers FieldInterpretation.real PowerExtension.real
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℝ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.real, FieldInterpretation.real, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq_some_iff _ _).1 hn).symm
  omega

/-- #11: at `a = b = e = 1`, `f = 0` the integrand is a constant, but the result divides by `f`. -/
theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction_not_holds_real :
    ¬rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then 0 else if s = "m" then 2⁻¹ else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env]
    exact ⟨⟨0, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, by norm_num⟩
  have ht1 : Real.tan 1 ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos
    (by linarith [Real.pi_gt_three])).ne'
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.body := by
    simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env,
      Function.update]
    exact ⟨Or.inl (by linarith), ⟨hc1.ne', Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.integrals, i.2 = J := by simp
    [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers FieldInterpretation.real PowerExtension.real
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℝ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.real, FieldInterpretation.real, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq_some_iff _ _).1 hn).symm
  omega

/-- The same constants over `ℂ`. -/
theorem rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction_not_holds_complex :
    ¬rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then 0 else if s = "m" then -(3 * 2⁻¹) else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env]
    exact ⟨⟨-2, (intValue?_eq_some_iff _ _).2 (by norm_num [Complex.cpow_neg_one])⟩, by norm_num⟩
  have hc2 : Complex.cos 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact_mod_cast hc1.ne'
  have hs2 : Complex.sin 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact_mod_cast hs1.ne'
  have ht1 : Complex.tan 1 ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs2 hc2
  have hb : (1 : ℂ) + Complex.sin 1 ∈ Complex.slitPlane := by
    have : (1 : ℂ) + Complex.sin 1 = ((1 + Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.body := by
    simp [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨Or.inl hb, ⟨hc2, Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.integrals, i.2 = J := by simp
    [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq_some_iff _ _).1 hn).symm
  omega

/-- The same constants over `ℂ`. -/
theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction_not_holds_complex :
    ¬rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then 0 else if s = "m" then 2⁻¹ else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env]
    exact ⟨⟨0, (intValue?_eq_some_iff _ _).2 (by norm_num [Complex.cpow_neg_one])⟩, by norm_num⟩
  have hc2 : Complex.cos 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact_mod_cast hc1.ne'
  have hs2 : Complex.sin 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact_mod_cast hs1.ne'
  have ht1 : Complex.tan 1 ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs2 hc2
  have hb : (1 : ℂ) + Complex.sin 1 ∈ Complex.slitPlane := by
    have : (1 : ℂ) + Complex.sin 1 = ((1 + Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.body := by
    simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨Or.inl hb, ⟨hc2, Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.integrals, i.2 = J := by simp
    [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq_some_iff _ _).1 hn).symm
  omega

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.x rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.conditions rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.body rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.result
      rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.integrals rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have he : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "p" (by decide) hF)
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.sin u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.sin
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨trivial, hcos, (env "a" + env "b" * I.sin u), (env "b"), I.sin u, hr0, h0b, hsin, rfl,
      fun N ha hb hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have fx : Function.update env "x" (env "b" * I.sin u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have g1 : (env "a" + (((-1 : ℤ) : 𝕜) * (env "b" * I.sin u))) = N.monomial (-1) 2 2 0 := N.mon_of_mul
      ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination he)
      hq
    have g2 : (env "a" + (env "b" * I.sin u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.sin w))) hφ).trans g2
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "p") K vtan hp (.shift_exponent (m := "m") (z := -jp) K
      (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm))) vg2 ⟨trivial, ⟨⟨trivial, ⟨trivial,
      trivial⟩⟩, ((ConstantValue.inv K (.int 2) (by norm_num)) _ (.update (x := "x") (N := "I1") _)).1⟩⟩
      (show (env "m" + ((((-1 : ℤ) : 𝕜) * (env "p" + ((1 : ℤ) : 𝕜))) * P.pow (((2 : ℤ) : 𝕜)) ((-1 :
      ℤ) : 𝕜))) = env "m" + ((-jp : ℤ) : 𝕜) from (by
          rw [hp]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K (.var fx) (S.hasIntegerValue_variable (m := "p") hp (by decide)))) (.pow K (.pow K ⟨⟨trivial, ⟨trivial,
      trivial⟩⟩, g1⟩ (.half K (.add (S.hasIntegerValue_variable (m := "p") hp (by decide)) (.lit 1)) (jp) (by ring)))
      (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution .real :=
  rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution .complex :=
  rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.x rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.conditions rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.body rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.result
      rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.integrals rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "p" (by decide) hF)
    refine ⟨trivial, hcos, 1, env "b", I.sin u, one_ne_zero, h0b, hsin, rfl, fun N ha hb hc' ht hφ
      => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have fx : Function.update env "x" (env "b" * I.sin u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 - (env "b" * I.sin u) ^ 2 = N.monomial 0 2 2 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "p") K vtan hp (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.expression_to_variable (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K (.var fx)
      (S.hasIntegerValue_variable (m := "p") hp (by decide)))) (.pow K (.pow K (.sub_square_var K hy (S.square (m :=
      "b") K (by decide)) q1) (.half K (.add (S.hasIntegerValue_variable (m := "p") hp (by decide)) (.lit 1)) (jp) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution .real :=
  rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution .complex :=
  rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hb₀ : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : ∃ k : ℤ, env "p" * 2⁻¹ = k := by
      simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
        (List.mem_of_getElem? (i := 2) rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_exists_int_of_nint_condition (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "a" * σ * (env "b" * env "f")⁻¹, fun v => env "b" * Real.sin (env "e" + env
      "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.2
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
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    have hs : Real.sin (env "e" + env "f" * v) ≠ 0 := left_ne_zero_of_mul (hF.1.2.elim (fun h =>
      h.ne') fun h => h.1)
    have hp' : ∃ k : ℤ, env "p" = k := hp.imp' (2 * ·) fun k h => by push_cast; linarith
    have k₁ : 0 < env "b" * Real.sin (env "e" + env "f" * v) ∨ env "b" * Real.sin (env "e" + env "f"
      * v) ≠ 0 ∧ ∃ k : ℤ, env "p" = k := .inr ⟨mul_ne_zero hb₀ hs, hp'⟩
    have eb : env "b" ^ env "p" = env "a" ^ env "p" := by
      rw [RealRule.rpow_even hp, RealRule.rpow_even (u := env "a") hp, (sq_eq_sq_iff_abs_eq_abs _
        _).1 (show env "b" ^ 2 = env "a" ^ 2 by linarith)]
    have ei : (Real.cos (env "e" + env "f" * v))⁻¹ ^ env "p" = (|Real.cos (env "e" + env "f" * v)| ^
      env "p")⁻¹ := by
      rw [RealRule.rpow_even hp, abs_inv, Real.inv_rpow (abs_nonneg _)]
    have e₁ : env "a" + -1 * (env "b" * Real.sin (env "e" + env "f" * v)) = env "a" + -1 * env "b" *
      Real.sin (env "e" + env "f" * v) := by ring
    have e₃ : (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ (env "m" + -1 * (env "p" + 1)
      * 2⁻¹) = (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" * ((env "a" + env
      "b" * Real.sin (env "e" + env "f" * v)) ^ ((env "p" + 1) * 2⁻¹))⁻¹ := by
      rw [← Real.rpow_neg x₁.le, ← Real.rpow_add x₁]
      ring_nf
    have e₄ : ((env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ ((env "p" + 1) * 2⁻¹))⁻¹ *
      ((env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) ^ ((env "p" + 1) * 2⁻¹))⁻¹ = (env
      "a" ^ env "p" * |Real.cos (env "e" + env "f" * v)| ^ env "p" * (env "a" * |Real.cos (env "e" +
      env "f" * v)|))⁻¹ := by
      rw [← mul_inv, RealRule.rpow_half_add_one x₁ x₂ hac x₃, p₁, x₄]
    have q₁ := (Real.rpow_pos_of_pos x₂ ((env "p" + 1) * 2⁻¹)).ne'
    rw [s₀, e₁]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD.const_mul (env "b"), mul_ne_zero hb₀ hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      exact s₂.symm
    · rw [RealRule.mul_rpow_of_int_exponent hp', RealRule.mul_rpow_of_int_exponent hp', ei, eb, e₃]
      rw [show ∀ B M U W Z : ℝ, B * (M * U) * W * Z = B * M * (U * W) * Z from fun _ _ _ _ _ => by
        ring, e₄]
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize (Real.sin (env "e" + env "f" * v)) ^ env "p" = B at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(B * M) * s₂

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.conditions rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.body rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * m - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * m + -1 * 1) * I.cos (e + f * x) ≠ 0 := by
    rw [show a * f * (2 * m + -1 * 1) * I.cos (e + f * x) = a * I.cos (e + f * x) * f *
        (2 * m - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) ((L.fn.tan_ne _ H4))) (H1)) (hn1)
  have hn3 : a ^ 2 * (2 * m + -1 * 1) ≠ 0 := by
    rw [show a ^ 2 * (2 * m + -1 * 1) = (2 * m - 1) * a ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨hp2.1, pow_ne_zero _ ((L.fn.tan_ne _ H4))⟩, ⟨⟨H5, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (I.cos (e + f * x) * I.tan
      (e + f * x) + I.sin (e + f * x)))) / I.cos (e + f * x)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * b ^ 2 * m) / (a *
      (2 * m - 1) * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (2 * a * m * I.sin
      (e + f * x) ^ 2 + a * m - a * I.sin (e + f * x) ^ 2 + 2 * b * m * I.sin
      (e + f * x) ^ 3 - b * I.sin (e + f * x) ^ 3))) / ((2 * m - 1) * a ^ 2 * I.cos
      (e + f * x) ^ 2 * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H4)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : 2 * m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * m - 1 = 2 * m + -1 * 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_01_03Rule007TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.conditions rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.body rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨hq1, Ho1, -, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1 + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h => Ho1 ⟨0, by push_cast; linear_combination (1) * h⟩
  have hn2 : b * f * m * I.cos (e + f * x) ≠ 0 := by
    rw [show b * f * m * I.cos (e + f * x) = b * I.cos (e + f * x) * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) ((L.fn.tan_ne _ H4))) (H1)) (hn1)
  have hn3 : b * m ≠ 0 := by
    rw [show b * m = b * m by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, pow_ne_zero _ ((L.fn.tan_ne _ H4))⟩, ⟨⟨hp1.1, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (I.cos (e + f * x) * I.tan
      (e + f * x) + I.sin (e + f * x)))) / I.cos (e + f * x)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * (m + 1))) / (m * I.cos
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H4)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_01_03Rule008TanSquaredTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

/-- `rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction` where the denominators of the result are not zero. -/
def rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate : CalculusRule := {rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction with
  id := rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.id ++ "Nondegenerate"
  conditions := rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate.conditions rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate.body
        rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate.result rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate, rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Ho1, H1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hw1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ hF.1) (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination a * h - hq1)];
        ring)
  have hw2 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ hF.1) (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by linear_combination hq1 + b * h)];
        ring)
  obtain ⟨H2, H3, H4⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H2 (by push_cast; ring)
  have hb1 : (a + b * I.sin (e + f * x)) ^ k1 = (a + b * I.sin (e + f * x)) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ k1) k1 H2
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 + 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x)) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 1 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (k1 + 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x)) := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + 1) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin
      (e + f * x)))) (k1 + 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + 1 + -1) (r :=
      I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ k1) k1
      (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H4 (by linear_combination I.tan (e + f * x) * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn4 : a * f * I.tan (e + f * x) ≠ 0 := by
    rw [show a * f * I.tan (e + f * x) = a * f * I.tan (e + f * x) by ring]
    exact mul_ne_zero (mul_ne_zero (hw1) (H1)) (hn1)
  refine ⟨⟨hp2.1, hn2⟩, ⟨⟨⟨hp2.1, H3, hn4⟩, pow_ne_zero _ (hw2)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (e + f * x)) ^ k1 * I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * a ^ 3 * I.cos (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) *
      (k1 : 𝕜) + 3 * a ^ 3 * I.cos (e + f * x) * I.sin (e + f * x) * I.tan
      (e + f * x) + 2 * a ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 3 * a ^ 3 * I.sin
      (e + f * x) ^ 2 + 2 * a ^ 2 * b * I.cos (e + f * x) * I.sin (e + f * x) ^ 2 * I.tan
      (e + f * x) * (k1 : 𝕜) + 3 * a ^ 2 * b * I.cos (e + f * x) * I.sin (e + f * x) ^ 2 * I.tan
      (e + f * x) - 2 * a ^ 2 * b * I.cos (e + f * x) * I.tan (e + f * x) *
      (k1 : 𝕜) - a ^ 2 * b * I.cos (e + f * x) * I.tan (e + f * x) + 2 * a ^ 2 * b * I.sin
      (e + f * x) ^ 3 * (k1 : 𝕜) + 3 * a ^ 2 * b * I.sin (e + f * x) ^ 3 - 2 * a ^ 2 * b * I.sin
      (e + f * x) * (k1 : 𝕜) - a ^ 2 * b * I.sin (e + f * x) - 2 * a * b ^ 2 * I.cos
      (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) * (k1 : 𝕜) - 3 * a * b ^ 2 * I.cos
      (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) - 2 * a * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - 3 * a * b ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) * (k1 : 𝕜) + 3 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) - 2 * b ^ 3 * I.cos (e + f * x) * I.sin (e + f * x) ^ 2 * I.tan
      (e + f * x) - 2 * b ^ 3 * I.sin (e + f * x) ^ 3))) / (2 * a * I.cos (e + f * x) * I.sin
      (e + f * x) * b ^ 2 * I.tan (e + f * x) ^ 2)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (e + f * x)) ^ k1 * b * I.sin (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1))) / (2 * a * I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (e + f * x)) ^ k1 * I.sin (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * a * I.sin (e + f * x) * (k1 : 𝕜) + 3 * a * I.sin
      (e + f * x) + 2 * b * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 3 * b * I.sin
      (e + f * x) ^ 2 - 2 * b * (k1 : 𝕜) - b))) / (2 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2)) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H3)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize (a + b * X1) ^ k1 = X3 at *
  generalize I.tan (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  field_simp
  ring

theorem rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_real : rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_complex : rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_01_01_03Rule010PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction` where the denominators of the result are not zero. -/
def rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate : CalculusRule := {rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction with
  id := rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.id ++ "Nondegenerate"
  conditions := rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.conditions rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.body
        rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.result rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate, rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hq1, ⟨k1, hi1⟩, -, H1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hw1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ hF.1) (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination a * h - hq1)];
        ring)
  obtain ⟨H2, H3, H4⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H2 (by push_cast; ring)
  have hb1 : (a + b * I.sin (e + f * x)) ^ k1 = (a + b * I.sin (e + f * x)) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ k1) k1 H2
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + -1) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin
      (e + f * x))⁻¹)) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H4 (by linear_combination I.tan (e + f * x) * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn4 : f * I.tan (e + f * x) ≠ 0 := by
    rw [show f * I.tan (e + f * x) = f * I.tan (e + f * x) by ring]
    exact mul_ne_zero (H1) (hn1)
  refine ⟨⟨hp1.1, hn2⟩, ⟨⟨⟨hp1.1, H3, hn4⟩, hw1⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (e + f * x)) ^ k1 * I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1) * (a * I.sin (e + f * x) - b))) / (2 * a * I.sin
      (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (e + f * x)) ^ k1 * b * I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1))) / (2 * I.cos (e + f * x) * I.tan (e + f * x) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (e + f * x)) ^ k1 * I.sin (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1))) / (2 * a * I.cos (e + f * x) * I.tan
      (e + f * x) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H3)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize (a + b * X1) ^ k1 = X3 at *
  generalize I.tan (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_real : rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_complex : rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.conditions rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.body rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.result rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H7 (by linear_combination I.tan (e + f * x) ^ 3 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : I.sin (e + f * x) ^ 3 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 3 = I.sin (e + f * x) ^ 3 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : 3 * a ^ 2 * b * f * ((k1 : 𝕜) / 2 + 1) * I.sin (e + f * x) ^ 2 ≠ 0 := by
    rw [show 3 * a ^ 2 * b * f * ((k1 : 𝕜) / 2 + 1) * I.sin (e + f * x) ^ 2 = (3 / 2) * b * f *
        ((k1 : 𝕜) + 2) * a ^ 2 * I.sin (e + f * x) ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))
        (hn4)) (pow_ne_zero _ H2)) (pow_ne_zero _ hn2)
  have hn6 : 3 * a ^ 2 * b * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 3 * a ^ 2 * b * ((k1 : 𝕜) / 2 + 1) = (3 / 2) * b * ((k1 : 𝕜) + 2) * a ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn4)) (pow_ne_zero _ H2)
  refine ⟨⟨hp1.1, hn3⟩, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4))
      (hn3)⟩, hp1.1, hn5⟩, hn6⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2) * (24 * a ^ 3 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) + 24 * a ^ 3 * I.sin (e + f * x) ^ 3 - 24 * a ^ 3 * I.sin
      (e + f * x) - 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + 12 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) ^ 2 + 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) + 12 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * b * I.sin (e + f * x) ^ 4 - 24 * a ^ 2 * b * I.sin
      (e + f * x) ^ 2 - a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 + 6 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) - 8 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) - a * b ^ 2 * I.sin
      (e + f * x) ^ 3 * (k1 : 𝕜) ^ 2 + 6 * a * b ^ 2 * I.sin (e + f * x) ^ 3 *
      (k1 : 𝕜) - 8 * a * b ^ 2 * I.sin (e + f * x) ^ 3 + a * b ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 - 6 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) + 8 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 6 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - 8 * b ^ 3 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 - b ^ 3 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 2 + 6 * b ^ 3 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 8 * b ^ 3 * I.sin (e + f * x) ^ 4 + b ^ 3 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 6 * b ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 8 * b ^ 3 * I.sin
      (e + f * x) ^ 2)) / (6 * b * ((k1 : 𝕜) + 2) * a ^ 2 * I.cos (e + f * x) ^ 3 * I.sin
      (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (24 * a ^ 3 * I.sin
      (e + f * x) - 6 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) - 12 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * b * I.sin (e + f * x) ^ 2 - a * b ^ 2 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 + 6 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) - 8 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 + 6 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) - 8 * b ^ 3 * I.sin (e + f * x) ^ 2)) / (6 * b *
      ((k1 : 𝕜) + 2) * a ^ 2 * I.cos (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hn7 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn4)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_real : rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_complex : rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction.HoldsForAllExponents .complex := rubi04_01_01_03Rule019PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.conditions rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.body rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.result rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H1, -, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H8 (by linear_combination I.tan (e + f * x) ^ 3 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : I.sin (e + f * x) ^ 2 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 2 = I.sin (e + f * x) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  refine ⟨⟨H6, hn3⟩, ⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4))
      (pow_ne_zero _ (hn2))⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (H2))) (H4)) (hn3)⟩, mul_ne_zero (by norm_num) (pow_ne_zero _ (H2))⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2) * (24 * a ^ 2 * I.cos
      (e + f * x) ^ 2 + 24 * a ^ 2 * I.sin (e + f * x) ^ 4 - 24 * a ^ 2 * I.sin
      (e + f * x) ^ 2 - b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 6 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - 8 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 - b ^ 2 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 2 + 6 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 8 * b ^ 2 * I.sin (e + f * x) ^ 4 + b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 6 * b ^ 2 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 8 * b ^ 2 * I.sin
      (e + f * x) ^ 2)) / (24 * a ^ 2 * I.cos (e + f * x) ^ 3 * I.sin (e + f * x) ^ 4 * I.tan
      (e + f * x) ^ 4)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (24 * a ^ 2 * I.cos
      (e + f * x) ^ 2 - 24 * a ^ 2 * I.sin (e + f * x) ^ 2 + b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 6 * b ^ 2 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) + 8 * b ^ 2 * I.sin
      (e + f * x) ^ 2))) / (24 * a ^ 2 * I.cos (e + f * x) ^ 4 * I.tan (e + f * x) ^ 4))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H7)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  field_simp
  ring

theorem rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_real : rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_complex : rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction.HoldsForAllExponents .complex := rubi04_01_01_03Rule021PowerOfLinearInSinOverTanFourthPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.conditions rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.body rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.result rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H9 (by linear_combination I.tan (e + f * x) ^ 5 * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : I.sin (e + f * x) ^ 4 ≠ 0 := by
    rw [show I.sin (e + f * x) ^ 4 = I.sin (e + f * x) ^ 4 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : (k1 : 𝕜) - 2 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination (1 / 2) * h)
  have hn5 : (k1 : 𝕜) ≠ 0 := fun h => H6 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp <;> ring), h, zero_mul])
  have hn6 : b ^ 2 * f * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) * I.sin (e + f * x) ^ 3 ≠ 0 := by
    rw [show b ^ 2 * f * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) * I.sin (e + f * x) ^ 3 =
        (1 / 4) * ((k1 : 𝕜) - 2) * f * (k1 : 𝕜) * b ^ 2 * I.sin (e + f * x) ^ 3 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4))
        (H5)) (hn5)) (pow_ne_zero _ H4)) (pow_ne_zero _ hn2)
  have hn7 : 20 * a ^ 2 * b ^ 2 * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) ≠ 0 := by
    rw [show 20 * a ^ 2 * b ^ 2 * ((k1 : 𝕜) / 2) * ((k1 : 𝕜) / 2 + -1 * 1) = 5 * ((k1 : 𝕜) - 2) *
        (k1 : 𝕜) * a ^ 2 * b ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5))
        (pow_ne_zero _ H3)) (pow_ne_zero _ H4)
  refine ⟨⟨H7, hn3⟩, ⟨⟨⟨⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H5))
      (pow_ne_zero _ (hn2))⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (H3))) (H5)) (hn3)⟩, hp1.1, hn6⟩, hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (H4) (H5)) (H6)) (pow_ne_zero _ (hn2))⟩, hn7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (I.cos
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x)) * (I.cos (e + f * x) ^ 2 * I.tan
      (e + f * x) ^ 2 - I.cos (e + f * x) * I.sin (e + f * x) * I.tan (e + f * x) + I.sin
      (e + f * x) ^ 2) * (I.cos (e + f * x) ^ 2 * I.tan (e + f * x) ^ 2 + I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) + I.sin (e + f * x) ^ 2) * (960 * a ^ 4 * I.cos
      (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 + 960 * a ^ 4 * I.sin
      (e + f * x) ^ 4 - 960 * a ^ 4 * I.sin (e + f * x) ^ 2 + 160 * a ^ 3 * b * I.cos
      (e + f * x) ^ 2 * I.sin (e + f * x) ^ 3 * (k1 : 𝕜) + 160 * a ^ 3 * b * I.sin
      (e + f * x) ^ 5 * (k1 : 𝕜) - 160 * a ^ 3 * b * I.sin (e + f * x) ^ 3 *
      (k1 : 𝕜) - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) ^ 2 + 320 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 320 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin
      (e + f * x) ^ 4 - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 6 *
      (k1 : 𝕜) - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 6 - 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) + 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 + 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 4 - 16 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 3 + 76 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 96 * b ^ 4 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + b ^ 4 * I.sin (e + f * x) ^ 4 * (k1 : 𝕜) ^ 4 - 16 * b ^ 4 * I.sin
      (e + f * x) ^ 4 * (k1 : 𝕜) ^ 3 + 76 * b ^ 4 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) ^ 2 - 96 * b ^ 4 * I.sin (e + f * x) ^ 4 * (k1 : 𝕜) - b ^ 4 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 4 + 16 * b ^ 4 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 3 - 76 * b ^ 4 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 + 96 * b ^ 4 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜)))) / (80 * ((k1 : 𝕜) - 2) * (k1 : 𝕜) * a ^ 2 * b ^ 2 * I.cos
      (e + f * x) ^ 5 * I.sin (e + f * x) ^ 6 * I.tan (e + f * x) ^ 6)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (960 * a ^ 4 * I.sin
      (e + f * x) ^ 2 + 160 * a ^ 3 * b * I.sin (e + f * x) ^ 3 *
      (k1 : 𝕜) + 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 4 *
      (k1 : 𝕜) ^ 2 - 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 4 *
      (k1 : 𝕜) - 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 + 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + 80 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 160 * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) + 160 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 *
      (k1 : 𝕜) - 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 4 - 160 * a ^ 2 * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 + 320 * a ^ 2 * b ^ 2 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) + b ^ 4 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 4 - 16 * b ^ 4 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) ^ 3 + 76 * b ^ 4 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - 96 * b ^ 4 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜)))) / (80 * ((k1 : 𝕜) - 2) *
      (k1 : 𝕜) * a ^ 2 * b ^ 2 * I.cos (e + f * x) ^ 6 * I.tan (e + f * x) ^ 6)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H8)
  have hn8 : (k1 : 𝕜) / 2 + -1 * 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + -1 * 1 = (1 / 2) * ((k1 : 𝕜) - 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn4)
  rw [show (k1 : 𝕜) - 2 = 2 * ((k1 : 𝕜) / 2 + -1 * 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.tan (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_real : rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.HoldsForAllExponents .real := rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_complex : rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction.HoldsForAllExponents .complex := rubi04_01_01_03Rule022PowerOfLinearInSinOverTanSixthPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion_holds_complex : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion_holds_real : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "g")) (.int 0))]
    (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy, rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "g")) (.int 0))]
    (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy, rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "g")) (.int 0))]
    (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy, rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting_holds_complex_integer_exponents : rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting, rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate, Section04_01_01_03.conditionANonzeroOrMZero]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h2 := h (.eq (.var "p") (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting_holds_real_integer_exponents : rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate) rfl [(.or (.ne (.var "a") (.int 0)) (.eq (.var "m") (.int 0)))]
    (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting, rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate, Section04_01_01_03.conditionANonzeroOrMZero]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h1 := h (.int (.var "m")) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h2 := h (.eq (.var "p") (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_03Rule003TanPowerTimesPowerOfLinearInSinRewritingNondegenerate_holds_real_integer_exponents

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.1.1.3 #13: splitting into two integrals. -/
theorem rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.conditions rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.body
      rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.result rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hE1 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 4 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 4)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  have hs := hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (h1.add h2).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hb10 hb30 tri hc0 hs0
  grind

theorem rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_real : rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_complex : rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.HoldsForAllExponents .complex :=
  rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : p = 2 * (k2 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * (1 / I.cos
        (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : I.sin (e + f * x) ^ (2 * k2) = (I.sin (e + f * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k2) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : I.cos (e + f * x) ^ (-(2 * k2)) = ((I.cos (e + f * x) ^ k2) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n :=
      k2) (L.fn.tan_ne _ H6) (-2) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) (e := 2 * (k2 : 𝕜)) (r :=
      (I.sin (e + f * x) ^ k2) ^ 2 * ((I.cos (e + f * x) ^ k2) ^ 2)⁻¹) (2 * k2)
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ = I.sin (e + f * x) * I.cos (e + f * x) ^
          (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos (e + f * x)),
            show (-1 : ℤ) * (2 * k2) = -(2 * k2) by ring, hz1, hz2])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hz3 : a ^ (2 * k2) = (a ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2) H3 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a) (e := 2 * (k2 : 𝕜)) (r := (a ^ k2) ^ 2) (2 * k2) (H3)
      (by push_cast; ring) (hz3)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (e + f * x)) (e := 2 * (k2 : 𝕜)) (r := (I.sin
      (e + f * x) ^ k2) ^ 2) (2 * k2) (hn1)
      (by push_cast; ring) (hz1)
  have hz4 : (a + b * I.sin (e + f * x)) ^ (k1 - k2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ k2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2)
      (L.pow.ne_zero _ _ H8) 1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + -1 * (2 *
      (k2 : 𝕜)) * 2⁻¹) (r := (a + b * I.sin (e + f * x)) ^ k1 * ((a + b * I.sin
      (e + f * x)) ^ k2)⁻¹) (k1 - k2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hz5 : I.cos (e + f * x) ^ (2 * k2) = (I.cos (e + f * x) ^ k2) ^ 2 := zpow_eq_of_exponent_shift (n := k2)
      (L.fn.tan_ne _ H6) 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz6 : (a + b * I.sin (e + f * x)) ^ (-k2) = ((a + b * I.sin (e + f * x)) ^ k2)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      2 * (k2 : 𝕜) * 2⁻¹) (r := (a ^ k2) ^ 2 * (I.cos (e + f * x) ^ k2) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k2)⁻¹) k2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H3)) (pow_ne_zero _
      ((L.fn.tan_ne _ H6)))) (inv_ne_zero ((L.pow.ne_zero _ _ H8))))
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k2 = 2 * k2 by ring, show (-1 : ℤ) * k2 = -k2 by ring, hz3, hz5, hz6])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨hp4.1, hp5.1⟩, hp6.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k2 H3)))
      (pow_ne_zero _ ((zpow_ne_zero k2 (L.fn.tan_ne _ H6))))) (inv_ne_zero ((zpow_ne_zero k2
      (L.pow.ne_zero _ _ H8))))⟩, hp3.1, ?_⟩
  have hx3 : (a + b * I.sin (e + f * x)) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H8))
  have hx4 : a ^ k2 ≠ 0 := (zpow_ne_zero k2 H3)
  have hx5 : I.cos (e + f * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.fn.tan_ne _ H6))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize X1 ^ k2 = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize a ^ k2 = X6 at *
  generalize (a + b * X2) ^ k2 = X7 at *
  field_simp <;> ring

theorem rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := rubi04_01_01_03Rule004TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a * (I.cos (e + f * x))⁻¹ + -1 * b * (I.sin (e + f * x) * (I.cos
      (e + f * x))⁻¹) = a ^ 2 * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have hi : I.cos (e + f * x) * (I.cos (e + f * x))⁻¹ = 1 := mul_inv_cancel₀ (by
      first
        | exact L.fn.sec_ne _ (by tauto)
        | exact L.fn.tan_ne _ (by tauto))
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination (I.cos (e + f * x))⁻¹ * I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * (I.cos
        (e + f * x))⁻¹ * L.fn.sq (e + f * x) + a ^ 2 * I.cos (e + f * x) * hi
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2) (2 * k1) (H4)
      (by push_cast; ring) (hz1)
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hp3 := L.pow_eq_of_zpow_eq (v := (I.cos (e + f * x))⁻¹) (e := -1 * (k1 : 𝕜)) (r := I.cos
      (e + f * x) ^ k1) (-k1) (inv_ne_zero ((L.fn.tan_ne _ H6)))
      (by push_cast; ring) (by
      rw [show (I.cos (e + f * x))⁻¹ = I.cos (e + f * x) ^ (-1 : ℤ) by
          (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), ← zpow_mul (I.cos
            (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring])
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hz2 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.tan_ne _ H6) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : a ^ (-(2 * k1)) = ((a ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-2) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹) (e := -1 *
      (k1 : 𝕜)) (r := (I.cos (e + f * x) ^ k1)⁻¹ * ((a ^ k1) ^ 2)⁻¹ * (a + b * I.sin
      (e + f * x)) ^ k1) (-k1) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (H4)) ((L.fn.tan_ne _ H6)))
      (inv_ne_zero ((L.pow.ne_zero _ _ H8))))
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) * (a + b * I.sin (e + f * x))⁻¹ = I.cos (e + f * x) * a ^
          (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (a + b * I.sin (e + f * x)), show (2 : ℤ) * (-k1) = -(2 * k1) by
            ring, show (-1 : ℤ) * (-k1) = k1 by ring, hz2, hz3])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H6, H7⟩, (L.fn.sec_of _ (L.fn.tan_ne _ H6)), hp3.1⟩, ⟨(L.fn.sec_of _
      (L.fn.tan_ne _ H6)), H6⟩, hp4.1⟩, hp2.1, ?_⟩
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.tan_ne _ H6))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * (X2 * X1⁻¹)) p = X3 at *
  generalize (a + b * X2) ^ k1 = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  field_simp <;> ring

theorem rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := rubi04_01_01_03Rule006TanPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
