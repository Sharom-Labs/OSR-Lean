module

public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To095
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.ShiftedRootQuotient
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.TrigonometricRadicands
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02_02.Lemmas
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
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
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real_integer_exponents : rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.Holds .real := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  norm_num [rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting, Defined, eval, FieldInterpretation.real] at h ⊢
  refine ⟨h, ?_⟩
  obtain ⟨n, hn, _⟩ := h.1
  obtain ⟨m, hm, _⟩ := h.2
  simp only [hn, hm]
  linear_combination -((env "d" * Real.sin (env "e" + env "f" * env "x")) ^ n) *
    (env "a" + env "b" * Real.sin (env "e" + env "f" * env "x")) ^ m * circle

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1)), (.or (.gt (.int (-1)) (.var "n")) (.eq (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))), (.or (.gt (.int (-1)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))))] ++ [.ne (.app2 .mul (.var "a") (.var "b")) (.int 0)] }

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1))] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b d g s c w v : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
      ((((g^2)*((a*b))⁻¹)*((w*v)*(b+(((-1)*a)*s))))+((((g^2)*((a^2)+((-1)*(b^2))))*(((a*b)*d))⁻¹)*((w*(v*(d*s)))*((a+(b*s)))⁻¹))) := by
  simp only [mul_pow,circle]
  generalize heL : a+b*s = L at hL ⊢
  field_simp [ha, hb, hd, hL]
  subst L
  ring

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b _d g s c w v : ℝ) (hb : b ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
      ((((g^2)*((b^2))⁻¹)*((w*v)*(a+(((-1)*b)*s))))+((-1)*((((g^2)*((a^2)+((-1)*(b^2))))*((b^2))⁻¹)*((w*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  generalize heL : a+b*s = L at hL ⊢
  field_simp [hb, hL]
  subst L
  ring

theorem rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b d g s c w v : ℝ) (hg : g ≠ 0) (hD : a^2-b^2 ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    ((w*(v*(d*s)))*((a+(b*s)))⁻¹) =
      (((((-1)*d)*(((a^2)+((-1)*(b^2))))⁻¹)*((w*v)*(b+(((-1)*a)*s))))+((((a*b)*d)*(((g^2)*((a^2)+((-1)*(b^2)))))⁻¹)*(((w*(g*c)^2)*v)*((a+(b*s)))⁻¹))) := by
  simp only [mul_pow,circle]
  simp only [neg_one_mul, ← sub_eq_add_neg]
  generalize heL : a+b*s = L at hL ⊢
  generalize heD : a^2-b^2 = D at hD ⊢
  field_simp [hg, hD, hL]
  subst L D
  ring

theorem rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b _d g s c w v : ℝ) (hg : g ≠ 0) (hD : a^2-b^2 ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    ((w*v)*((a+(b*s)))⁻¹) =
      (((1*(((a^2)+((-1)*(b^2))))⁻¹)*((w*v)*(a+(((-1)*b)*s))))+((-1)*(((b^2)*(((g^2)*((a^2)+((-1)*(b^2)))))⁻¹)*(((w*(g*c)^2)*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  simp only [neg_one_mul, ← sub_eq_add_neg]
  generalize heL : a+b*s = L at hL ⊢
  generalize heD : a^2-b^2 = D at hD ⊢
  field_simp [hg, hD, hL]
  subst L D
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.body (rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.result) (Section04.leftFactorOfSecondSummandOrZero rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at guardD
  have repair := guards _ (show rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions.getLast! ∈ rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion,rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion,rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at repair
  norm_num [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hbound := guards _ (show rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[3]! ∈ rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds, Defined, eval, FieldInterpretation.real, hpVal, hnVal] at hbound
  have jp : 1 < p := by exact_mod_cast hbound
  have hb := guards _ (show rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[5]! ∈ rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds, Defined, eval, FieldInterpretation.real,hnVal] at hb
  have jn : n < 0 := by
    rcases hb with hb | hb
    · have hlt : n < -1 := by exact_mod_cast hb
      omega
    · by_contra! hn0
      have hh : (0:ℝ) ≤ n := by exact_mod_cast hn0
      linarith
  have dq := nd (by omega)
  have hpShift : intValue? (env "p" + (-2:ℝ)) = some (p+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep : (env "g" * Real.cos (env "e" + env "f" * t))^p = (env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))*(env "g" * Real.cos (env "e" + env "f" * t))^2 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "g" * Real.cos (env "e" + env "f" * t)) (p+(-2)) 2 (by intro hh; omega) using 1
    norm_num
  have hnShift : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep := Toolkit.real_zpow_add_natCast_of_defined (env "d" * Real.sin (env "e" + env "f" * t)) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have algebra := rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))) ((env "d" * Real.sin (env "e" + env "f" * t))^n) repair.1 repair.2 dq.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow,hp,hn,hpShift,hnShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep nStep
  and_intros <;> first | (solve | simpa only [pStep,nStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  apply Section04_01_02_02.reductionHolds_neg_mul_assoc_second_integral
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.body (rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.result) (.app2 .mul (.int (-1)) (Section04.innerLeftFactorOfSecondSummand rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at guardD
  have repair := guards _ (show rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions.getLast! ∈ rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion,rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion,rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at repair
  norm_num [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hbound := guards _ (show rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[3]! ∈ rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds, Defined, eval, FieldInterpretation.real, hpVal, hnVal] at hbound
  have jp : 1 < p := by exact_mod_cast hbound
  have hpShift : intValue? (env "p" + (-2:ℝ)) = some (p+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep : (env "g" * Real.cos (env "e" + env "f" * t))^p = (env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))*(env "g" * Real.cos (env "e" + env "f" * t))^2 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "g" * Real.cos (env "e" + env "f" * t)) (p+(-2)) 2 (by intro hh; omega) using 1
    norm_num
  have algebra := rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^(p+(-2))) ((env "d" * Real.sin (env "e" + env "f" * t))^n) repair hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow,hp,hn,hpShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  and_intros <;> first | (solve | simpa only [pStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)

theorem rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.body (rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.result) (Section04.leftFactorOfSecondSummandOrZero rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.conditions by simp [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at guardD
  norm_num [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hbound := guards _ (show rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[3]! ∈ rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.conditions by simp [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds, Defined, eval, FieldInterpretation.real, hpVal, hnVal] at hbound
  have jp : p < -1 := by exact_mod_cast hbound
  have hb := guards _ (show rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[4]! ∈ rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.conditions by simp [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds, Defined, eval, FieldInterpretation.real,hnVal] at hb
  have jn : 0 < n := by exact_mod_cast hb
  have gp := pd (by omega)
  have hnShift : intValue? (env "n" + (-1:ℝ)) = some (n+(-1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep : (env "d" * Real.sin (env "e" + env "f" * t))^n = (env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))*(env "d" * Real.sin (env "e" + env "f" * t))^1 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "d" * Real.sin (env "e" + env "f" * t)) (n+(-1)) 1 (by intro hh; omega) using 1
    norm_num
  have hpShift : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep := Toolkit.real_zpow_add_natCast_of_defined (env "g" * Real.cos (env "e" + env "f" * t)) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have algebra := rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^(n+(-1))) gp.1 (by simpa [sub_eq_add_neg] using guardD) hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow,hp,hn,hnShift,hpShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep pStep
  and_intros <;> first | (solve | simpa only [nStep,pStep,pow_one] using identity) | (solve | tauto) | (intro h; omega)

theorem rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.Holds .real := by
  apply Section04_01_02_02.reductionHolds_neg_mul_assoc_second_integral
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.body (rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummandOrZero rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.result) (.app2 .mul (.int (-1)) (Section04.innerLeftFactorOfSecondSummand rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.result)) (by decide) (by decide)
  intro env guards t source
  have guardD := guards _ (show rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.conditions by simp [rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at guardD
  norm_num [rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hbound := guards _ (show rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[3]! ∈ rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.conditions by simp [rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds, Defined, eval, FieldInterpretation.real, hpVal, hnVal] at hbound
  have jp : p < -1 := by exact_mod_cast hbound
  have gp := pd (by omega)
  have hpShift : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep := Toolkit.real_zpow_add_natCast_of_defined (env "g" * Real.cos (env "e" + env "f" * t)) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have algebra := rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * Real.cos (env "e" + env "f" * t))^p) ((env "d" * Real.sin (env "e" + env "f" * t))^n) gp.1 (by simpa [sub_eq_add_neg] using guardD) hl (by linarith [Real.sin_sq_add_cos_sq (env "e"+env "f"*t)])
  norm_num [rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion, Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Section04.innerLeftFactorOfSecondSummand,Defined,eval,FieldInterpretation.real,RealFunctions.sec,-mul_inv_rev,-inv_pow,hp,hn,hpShift]
  have identity := algebra
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep
  and_intros <;> first | (solve | simpa only [pStep,pow_one] using identity) | (solve | tauto)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1)), (.or (.ge (.int (-2)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))))), (.or (.ge (.int (-2)) (.var "n")) (.eq (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b d g s c w v : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) (hl : a+b*s ≠ 0) (circle : c^2=1-s^2) :
  (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
  (((((g^2)*(a)⁻¹)*(w*v))+((-1)*(((b*(g^2))*(((a^2)*d))⁻¹)*(w*(v*(d*s))))))+((-1)*((((g^2)*((a^2)+((-1)*(b^2))))*(((a^2)*(d^2)))⁻¹)*((w*(v*(d*s)^2))*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  generalize hL : a+b*s = L at hl ⊢
  field_simp [ha,hd,hl]
  subst L
  ring

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b d g s c w v : ℝ) (hg : g ≠ 0) (hl : a+b*s ≠ 0) (circle : c^2=1-s^2) (hD : a^2-b^2 ≠ 0) :
  ((w*(v*(d*s)^2))*((a+(b*s)))⁻¹) =
  (((((a*(d^2))*(((a^2)+((-1)*(b^2))))⁻¹)*(w*v))+((-1)*(((b*d)*(((a^2)+((-1)*(b^2))))⁻¹)*(w*(v*(d*s))))))+((-1)*((((a^2)*(d^2))*(((g^2)*((a^2)+((-1)*(b^2)))))⁻¹)*(((w*(g*c)^2)*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  simp only [neg_one_mul, ←sub_eq_add_neg]
  generalize heD : a^2-b^2 = D at hD ⊢
  generalize hL : a+b*s = L at hl ⊢
  field_simp [hg,hl,hD]
  subst L D
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.Holds .real := by
  apply Section04_01.three_integral_expansion_holds_real rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.body (rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[1]!).2 (rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[2]!).2 (Section04_01.leftFactorsOfThreeSummands rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.result).1 (Section04_01.leftFactorsOfThreeSummands rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.result).2.1 (Section04_01.leftFactorsOfThreeSummands rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.result).2.2 (by decide) (by decide) (by decide)
  intro env guards t
  dsimp only
  intro source
  have guardD := guards _ (show rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at guardD
  have repair := guards _ (show rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions.getLast! ∈ rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real] at repair
  norm_num [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hpbound := guards _ (show rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[3]! ∈ rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real,hpVal] at hpbound
  have jp : 1 < p := by exact_mod_cast hpbound
  have hnbound := guards _ (show rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[4]! ∈ rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate])
  norm_num [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real,hnVal] at hnbound
  have jn : n < 0 := by 
    rcases hnbound with h | h
    · have h2 : n ≤ -2 := by
        rcases h with h | h <;> first | exact le_of_lt (by exact_mod_cast h) | exact le_of_eq (by exact_mod_cast h.symm)
      omega
    · by_contra! h0
      have hh : (0:ℝ) ≤ n := by exact_mod_cast h0
      linarith
  have dq := nd jn
  have hpShift2 : intValue? (env "p" + (-2:ℝ)) = some (p+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 : (env "g" * (Real.cos (env "e" + env "f" * t)))^p = (env "g" * (Real.cos (env "e" + env "f" * t)))^(p+(-2))*(env "g" * (Real.cos (env "e" + env "f" * t)))^2 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "g" * (Real.cos (env "e" + env "f" * t))) (p+(-2)) 2 (by intro h; omega) using 1
    norm_num
  have hnShift1 : intValue? (env "n" + (1:ℝ)) = some (n+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep1 := Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) n 1 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have hnShift2 : intValue? (env "n" + (2:ℝ)) = some (n+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep2 := Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) n 2 (fun h => mul_ne_zero (nd h).1 (nd h).2)
  have identity := rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.cos (env "e" + env "f" * t)))^(p+(-2))) ((env "d" * (Real.sin (env "e" + env "f" * t)))^n) repair dq.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)])
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at pStep2 nStep1 nStep2
  norm_num [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow,hp,hn,hpShift2,hnShift1,hnShift2]
  and_intros <;> first | (solve | simpa only [pStep2,nStep1,nStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto) | (intro h; omega)

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.Holds .real := by
  apply Section04_01.three_integral_expansion_holds_real rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.body (rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[1]!).2 (rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.integrals[2]!).2 (Section04_01.leftFactorsOfThreeSummands rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.result).1 (Section04_01.leftFactorsOfThreeSummands rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.result).2.1 (Section04_01.leftFactorsOfThreeSummands rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.result).2.2 (by decide) (by decide) (by decide)
  intro env guards t
  dsimp only
  intro source
  have guardD := guards _ (show rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.conditions by simp [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at guardD
  norm_num [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow] at source
  obtain ⟨⟨⟨p,hp,pd⟩,⟨n,hn,nd⟩⟩,hl⟩ := source
  have hpVal := (intValue?_eq_some_iff _ _).1 hp
  have hnVal := (intValue?_eq_some_iff _ _).1 hn
  have hpbound := guards _ (show rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[3]! ∈ rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.conditions by simp [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real,hpVal] at hpbound
  have jp : p < -1 := by exact_mod_cast hpbound
  have hnbound := guards _ (show rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.conditions[4]! ∈ rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.conditions by simp [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion])
  norm_num [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real,hnVal] at hnbound
  have jn : 1 < n := by exact_mod_cast hnbound
  have gp := pd (by omega)
  have hnShift2 : intValue? (env "n" + (-2:ℝ)) = some (n+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep2 : (env "d" * (Real.sin (env "e" + env "f" * t)))^n = (env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-2))*(env "d" * (Real.sin (env "e" + env "f" * t)))^2 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) (n+(-2)) 2 (by intro h; omega) using 1
    norm_num
  have hnShift1 : intValue? (env "n" + (-1:ℝ)) = some (n+(-1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hnVal]; push_cast; ring)
  have nStep1 : (env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-1)) = (env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-2))*(env "d" * (Real.sin (env "e" + env "f" * t)))^1 := by
    convert Toolkit.real_zpow_add_natCast_of_defined (env "d" * (Real.sin (env "e" + env "f" * t))) (n+(-2)) 1 (by intro h; omega) using 1
    congr 1
    omega
  have hpShift2 : intValue? (env "p" + (2:ℝ)) = some (p+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hpVal]; push_cast; ring)
  have pStep2 := Toolkit.real_zpow_add_natCast_of_defined (env "g" * (Real.cos (env "e" + env "f" * t))) p 2 (fun h => mul_ne_zero (pd h).1 (pd h).2)
  have identity := rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (env "a") (env "b") (env "d") (env "g") (Real.sin (env "e" + env "f" * t)) (Real.cos (env "e" + env "f" * t)) ((env "g" * (Real.cos (env "e" + env "f" * t)))^p) ((env "d" * (Real.sin (env "e" + env "f" * t)))^(n+(-2))) gp.1 hl (by linarith [Real.sin_sq_add_cos_sq (env "e" + env "f" * t)]) (by simpa [sub_eq_add_neg] using guardD)
  norm_num [-mul_inv_rev,-inv_pow] at identity
  norm_num [-mul_inv_rev,-inv_pow] at nStep2 nStep1 pStep2
  norm_num [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion, Section04_01.leftFactorsOfThreeSummands,Section04.leftFactorOfFirstSummandOrZero,Section04.leftFactorOfSecondSummandOrZero,Toolkit.leftFactorOrZero,Defined,eval,FieldInterpretation.real,-mul_inv_rev,-inv_pow,hp,hn,hnShift2,hnShift1,hpShift2]
  and_intros <;> first | (solve | simpa only [nStep2,nStep1,pStep2,pow_one,sub_eq_add_neg,add_assoc] using identity) | (solve | tauto) | (intro h; omega)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #63: rewriting as another integral. -/
theorem rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions
      rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body
        rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result
      rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn4, hn5, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.sin (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_add (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.sin (e + f * t)) (n + 1) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * I.sin (e + f * t)) (n + 2) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 2) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (d * I.sin (e + f * t)) n = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 3 = w2 at *
  generalize hw3 : m + n + 4 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents
  .complex :=
  rubi04_01_02_02Rule064CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #62: raising `n` by 1. -/
theorem rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions
      rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body
        rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result
      rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn5, hn3, hn4, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * I.sin (e + f * x)) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.sin (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * I.sin (e + f * t)) (n + 1) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * I.sin (e + f * t)) (n + 2) = P.pow (d * I.sin (e + f * t)) n *
    (d * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (d * I.sin (e + f * t)) (n + 2) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (d * I.sin (e + f * t)) n = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 4 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents
  .complex :=
  rubi04_01_02_02Rule063CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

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

/-- 4.1.2.2 #57: rewriting as another integral. -/
theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.body
      rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, -, -⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hb10 hb20
  grind

theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule057CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.2 #68: splitting into three integrals. -/
theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.body
      rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, -, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb20]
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
  clear hn1 hn2 hg1 hg2 hg3 hb10 hb20 hb30 hl1
  grind

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #69: splitting into two integrals. -/
theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.body
      rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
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
  clear hn1 hn2 hn3 hg1 hb10 hb20 hb30 hl1
  grind

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #70: splitting into two integrals. -/
theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.conditions
      rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.body
      rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.result rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb10]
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
  clear hn1 hn2 hg1 hb10 hb20 hb30 hl1
  grind

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #72: splitting into three integrals. -/
theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.conditions rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.body
      rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.result rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, hl2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_two _ hb20, K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10]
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
  clear hn1 hg1 hg2 hb10 hb20 hb30 hl1 hl2
  grind

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #73: splitting into two integrals. -/
theorem rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.conditions rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.body
      rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.result rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10]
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
  clear hn1 hg1 hg2 hb10 hb20 hb30 hl1
  grind

theorem rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule073CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.2.2 #74: splitting into two integrals. -/
theorem rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.conditions rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.body
      rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.result rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, -, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬g ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_two _ hb10]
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
  clear hn1 hg1 hg2 hb10 hb20 hb30 hl1
  grind

theorem rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule074CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 7)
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
    dsimp only [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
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
    · rw [RealRule.rpow_even hp, p₃, mul_assoc ((env "d" * Real.sin (env "e" + env "f" * v)) ^ env
      "n"), RealRule.rpow_add_half_mul_rpow_half_eq_abs x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(M * T) * s₂

theorem rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hg₀ : env "g" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "g") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hm : ∃ k : ℤ, env "m" = k := RealRule.exists_int_eval_eq_of_condition (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "a" ^ env "m" * env "g" * (env "g" * σ) ^ (env "p" + -1) * (env "f")⁻¹, fun
      v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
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
    · rw [q₀, q₄, eX, RealRule.mul_rpow_of_int_exponent hm, mul_assoc ((env "d" * Real.sin (env "e" + env "f" * v)) ^
      env "n"), RealRule.rpow_add_half_mul_rpow_half_eq_abs w₁ w₂ hc w₃]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      skip

theorem rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hg₀ : env "g" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "g") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 7)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_exists_int_of_nint_condition (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "g" * (env "g" * σ) ^ (env "p" + -1) * (env "f" * (env "a" ^ env "p" * (env
      "a")⁻¹))⁻¹, fun v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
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
      hF.2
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
    · rw [q₀, q₄, mul_assoc ((env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n"),
      RealRule.rpow_add_half_mul_rpow_half_eq_abs x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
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

theorem rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.conditions rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.body rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.result rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "d" = d at *
  obtain ⟨H1, Ho1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = ((-1) * 2 * p - 1) / 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 1) / 2) + 1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * (a + b * I.sin
      (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 1) / 2) + 1 + -1)
      (r := P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := p + -1 * 2) (r := P.pow (g * I.cos
      (e + f * x)) p * ((g * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : 2 * p - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : a * d * f * ((((-1) * 2 * p - 1) / 2) + 1) ≠ 0 := by
    rw [show a * d * f * ((((-1) * 2 * p - 1) / 2) + 1) = (-1 / 2) * a * d * f * (2 * p - 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H7)) (H3)) (hn2)
  have hn4 : 2 * a * ((((-1) * 2 * p - 1) / 2) + 1) ≠ 0 := by
    rw [show 2 * a * ((((-1) * 2 * p - 1) / 2) + 1) = (-1) * a * (2 * p - 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn2)
  refine ⟨⟨⟨hp5.1, hp2.1⟩, H10, H11⟩, ⟨⟨⟨⟨⟨hp1.1, H10⟩, hp2.1⟩, hn3⟩, hn4⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * d * p * I.sin (e + f * x) - a * d * I.sin
      (e + f * x) - a * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * p * I.sin
      (e + f * x) * I.root (d * I.sin (e + f * x)) 2 ^ 2 - 2 * b * I.sin (e + f * x) * I.root
      (d * I.sin (e + f * x)) 2 ^ 2))) / (a * d * I.sin (e + f * x) * I.root (d * I.sin
      (e + f * x)) 2 * (2 * p - 1) * I.cos (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 1) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * p * I.sin (e + f * x) ^ 2 - a * I.sin
      (e + f * x) ^ 2 - a + 2 * b * p * I.sin (e + f * x) - 2 * b * I.sin (e + f * x)))) /
      (a * d * I.sin (e + f * x) * I.root (d * I.sin (e + f * x)) 2 * (2 * p - 1) * I.cos
      (e + f * x) ^ 2)) hs1 ?_
  have hn5 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  have hn6 : I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination d * h)
  have hn7 : (((-1) * 2 * p - 1) / 2) + 1 ≠ 0 := by
    rw [show (((-1) * 2 * p - 1) / 2) + 1 = (-1 / 2) * (2 * p - 1) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show 2 * p - 1 = -2 * ((((-1) * 2 * p - 1) / 2) + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize P.pow (a + b * X1) (((-1) * 2 * p - 1) / 2) = X4 at *
  generalize I.root (d * X1) 2 = X5 at *
  generalize eD1 : (((-1) * 2 * p - 1) / 2) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_real : rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_complex : rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.HoldsForAllExponents .complex := rubi04_01_02_02Rule055CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.conditions rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.body rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.result rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "d" = d at *
  obtain ⟨H1, Hg1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = ((-1) * 2 * p - 3) / 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H10 H11
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 3) / 2) + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1
      (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := (((-1) * 2 * p - 3) / 2) + -1 * 1)
      (r := P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * (a + b * I.sin
      (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination (-2) * h)
  have hn3 : d * f * g * (2 * (((-1) * 2 * p - 3) / 2) + 1) ≠ 0 := by
    rw [show d * f * g * (2 * (((-1) * 2 * p - 3) / 2) + 1) = (-2) * d * f * g * (p + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H3)) (H2)) (hn2)
  have hn4 : g ^ 2 * (2 * (((-1) * 2 * p - 3) / 2) + 1) ≠ 0 := by
    rw [show g ^ 2 * (2 * (((-1) * 2 * p - 3) / 2) + 1) = (-2) * (p + 1) * g ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp4.1, hp5.1⟩, H10, H11⟩, ⟨⟨⟨⟨⟨hp1.1, H10⟩, H9⟩, hn3⟩, hn4⟩, fun _ => hn1⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * d * p * I.sin (e + f * x) + 3 * a * d * I.sin
      (e + f * x) - a * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * p * I.sin
      (e + f * x) * I.root (d * I.sin (e + f * x)) 2 ^ 2 + 2 * b * I.sin (e + f * x) * I.root
      (d * I.sin (e + f * x)) 2 ^ 2)) / (2 * d * I.sin (e + f * x) * I.root (d * I.sin
      (e + f * x)) 2 * (p + 1) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) (((-1) * 2 * p - 3) / 2) * P.pow
      (g * I.cos (e + f * x)) p * (2 * a * p * I.sin (e + f * x) ^ 2 + 3 * a * I.sin
      (e + f * x) ^ 2 - a + 2 * b * p * I.sin (e + f * x) + 2 * b * I.sin (e + f * x))) /
      (2 * d * I.sin (e + f * x) * I.root (d * I.sin (e + f * x)) 2 * (p + 1) * (a + b * I.sin
      (e + f * x)))) hs1 ?_
  have hn5 : I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination d * h)
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : 2 * (((-1) * 2 * p - 3) / 2) + 1 ≠ 0 := by
    rw [show 2 * (((-1) * 2 * p - 3) / 2) + 1 = (-2) * (p + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  rw [show p + 1 = (-1 / 2) * (2 * (((-1) * 2 * p - 3) / 2) + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (g * X2) p = X3 at *
  generalize P.pow (a + b * X1) (((-1) * 2 * p - 3) / 2) = X4 at *
  generalize I.root (d * X1) 2 = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * (((-1) * 2 * p - 3) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_real : rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_complex : rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction.HoldsForAllExponents .complex := rubi04_01_02_02Rule056CosPowerTimesPowerOfLinearInSinOverSqrtSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, Ho1, Ho2, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 2) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x)) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (d * I.sin (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 2 + -1) (r := P.pow
      (d * I.sin (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : a * d * f * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a * d * f * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * a * d * f * ((k2 : 𝕜) + 2) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H3)) (H2)) (hn1)
  have hn3 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : a ^ 2 * b * d ^ 2 * f * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a ^ 2 * b * d ^ 2 * f * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) = (1 / 4) *
        ((k2 : 𝕜) + 2) * b * f * a ^ 2 * d ^ 2 * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn1)) (H5)) (H2)) (pow_ne_zero _ H4)) (pow_ne_zero _ H3)) (hn3)
  have hn5 : a ^ 2 * b * d * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a ^ 2 * b * d * ((k2 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + 1) = (1 / 4) *
        ((k2 : 𝕜) + 2) * b * d * a ^ 2 * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H5)) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, ⟨hp3.1, hp2.1⟩, hn4⟩, hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (a ^ 3 * I.sin (e + f * x) * (k2 : 𝕜) ^ 2 + 6 * a ^ 3 * I.sin
      (e + f * x) * (k2 : 𝕜) + 8 * a ^ 3 * I.sin (e + f * x) + a ^ 2 * b * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) * (k2 : 𝕜) + 2 * a ^ 2 * b * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) + 2 * a ^ 2 * b * I.cos (e + f * x) ^ 2 * (k2 : 𝕜) + 4 * a ^ 2 * b * I.cos
      (e + f * x) ^ 2 + a ^ 2 * b * I.sin (e + f * x) ^ 2 * (k2 : 𝕜) ^ 2 + 6 * a ^ 2 * b * I.sin
      (e + f * x) ^ 2 * (k2 : 𝕜) + 8 * a ^ 2 * b * I.sin (e + f * x) ^ 2 - a * b ^ 2 * I.sin
      (e + f * x) * (k1 : 𝕜) ^ 2 - 2 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) *
      (k2 : 𝕜) - 10 * a * b ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) - a * b ^ 2 * I.sin (e + f * x) *
      (k2 : 𝕜) ^ 2 - 10 * a * b ^ 2 * I.sin (e + f * x) * (k2 : 𝕜) - 24 * a * b ^ 2 * I.sin
      (e + f * x) - b ^ 3 * I.sin (e + f * x) ^ 2 * (k1 : 𝕜) ^ 2 - 2 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) * (k2 : 𝕜) - 10 * b ^ 3 * I.sin (e + f * x) ^ 2 *
      (k1 : 𝕜) - b ^ 3 * I.sin (e + f * x) ^ 2 * (k2 : 𝕜) ^ 2 - 10 * b ^ 3 * I.sin
      (e + f * x) ^ 2 * (k2 : 𝕜) - 24 * b ^ 3 * I.sin (e + f * x) ^ 2))) / (b * ((k1 : 𝕜) + 2) *
      ((k2 : 𝕜) + 2) * a ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn6 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  have hn7 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn3)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  rw [show (k2 : 𝕜) + 2 = 2 * ((k2 : 𝕜) / 2 + 1) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k2 : 𝕜) / 2) = X2 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k2 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_02Rule059CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.body rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.result rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H1, ⟨k1, hi1⟩, ⟨k2, hi2⟩, Ho1, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : n = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (d * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 2) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x)) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := d * I.sin (e + f * x)) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (d * I.sin (e + f * x)) ((k2 : 𝕜) / 2)) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b ^ 2 * d * f * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a * b ^ 2 * d * f * ((k1 : 𝕜) / 2 + 1) = (1 / 2) * a * d * f *
        ((k1 : 𝕜) + 2) * b ^ 2 by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H4))
        (H3)) (hn1)) (pow_ne_zero _ H7)
  have hn3 : (k1 : 𝕜) + (k2 : 𝕜) + 8 ≠ 0 := fun h => H2 (by linear_combination (1 / 2) * h)
  have hn4 : a * b ^ 2 * ((k1 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4) ≠ 0 := by
    rw [show a * b ^ 2 * ((k1 : 𝕜) / 2 + 1) * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4) =
        (1 / 4) * a * b ^ 2 * ((k1 : 𝕜) + (k2 : 𝕜) + 8) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6))
        (pow_ne_zero _ H7)) (hn3)) (hn1)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, ⟨hp3.1, hp2.1⟩, mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (H7)) (H4)) (H3)) (H2)⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (d * I.sin
      (e + f * x)) ((k2 : 𝕜) / 2) * (a ^ 3 * (k2 : 𝕜) ^ 2 + 8 * a ^ 3 *
      (k2 : 𝕜) + 12 * a ^ 3 + 2 * a ^ 2 * b * I.sin (e + f * x) * (k1 : 𝕜) + a ^ 2 * b * I.sin
      (e + f * x) * (k2 : 𝕜) ^ 2 + 8 * a ^ 2 * b * I.sin (e + f * x) *
      (k2 : 𝕜) + 16 * a ^ 2 * b * I.sin (e + f * x) - a * b ^ 2 * I.cos (e + f * x) ^ 2 *
      (k1 : 𝕜) ^ 2 - a * b ^ 2 * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) *
      (k2 : 𝕜) - 10 * a * b ^ 2 * I.cos (e + f * x) ^ 2 * (k1 : 𝕜) - 2 * a * b ^ 2 * I.cos
      (e + f * x) ^ 2 * (k2 : 𝕜) - 16 * a * b ^ 2 * I.cos (e + f * x) ^ 2 + 2 * a * b ^ 2 * I.sin
      (e + f * x) ^ 2 * (k1 : 𝕜) + 4 * a * b ^ 2 * I.sin (e + f * x) ^ 2 - a * b ^ 2 *
      (k1 : 𝕜) ^ 2 - 2 * a * b ^ 2 * (k1 : 𝕜) * (k2 : 𝕜) - 12 * a * b ^ 2 * (k1 : 𝕜) - a * b ^ 2 *
      (k2 : 𝕜) ^ 2 - 12 * a * b ^ 2 * (k2 : 𝕜) - 32 * a * b ^ 2 - b ^ 3 * I.sin (e + f * x) *
      (k1 : 𝕜) ^ 2 - 2 * b ^ 3 * I.sin (e + f * x) * (k1 : 𝕜) * (k2 : 𝕜) - 12 * b ^ 3 * I.sin
      (e + f * x) * (k1 : 𝕜) - b ^ 3 * I.sin (e + f * x) * (k2 : 𝕜) ^ 2 - 12 * b ^ 3 * I.sin
      (e + f * x) * (k2 : 𝕜) - 32 * b ^ 3 * I.sin (e + f * x))) / (a * ((k1 : 𝕜) + 2) * b ^ 2 *
      ((k1 : 𝕜) + (k2 : 𝕜) + 8))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hn5 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  rw [show (k1 : 𝕜) + (k2 : 𝕜) + 8 = 2 * ((k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k2 : 𝕜) / 2) = X2 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + (k2 : 𝕜) / 2 + 4 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_02Rule061CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "b")) (.int 0))]
    (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "b")) (.int 0))]
    (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "b")) (.int 0))]
    (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents

section

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem hasDerivAt_list_sum {ι : Type} {f : ι → 𝕜 → 𝕜} {f' : ι → 𝕜} {t : 𝕜} :
    ∀ l : List ι, (∀ i ∈ l, HasDerivAt (f i) (f' i) t) →
      HasDerivAt (fun v => (l.map fun i => f i v).sum) (l.map f').sum t
  | [], _ => by simpa using hasDerivAt_const t (0 : 𝕜)
  | i :: l, h => by
    simpa using (h i (by simp)).fun_add (hasDerivAt_list_sum l fun j hj => h j (by simp [hj]))

private theorem InterpretationLaws.substitution_terms (L : InterpretationLaws I P) {x : String} {cs : List Condition} {F G : Expr}
    {ints subs : List (String × Expr)}
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) F) → ∃ c y' : String → 𝕜,
        (∀ i ∈ ints, HasDerivAt (substitutedValueAtWithPowers I P env subs x i.1) (y' i.1) t ∧
          (∀ᶠ v in 𝓝 t, ∀ g, subs.lookup i.1 = some g → TermIsDefined I P (Function.update env x v) g) ∧
          ∀ᶠ w in 𝓝 (substitutedValueAtWithPowers I P env subs x i.1 t), TermIsDefined I P (Function.update env x w) i.2) ∧
        exprValue I P (Function.update env x t) F = (ints.map fun i =>
          c i.1 * (exprValue I P (Function.update env x (substitutedValueAtWithPowers I P env subs x i.1 t)) i.2 * y' i.1)).sum ∧
        ∀ᶠ v in 𝓝 t, ∀ Φ : String → 𝕜 → 𝕜,
          TermIsDefined I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env (ints.map (·.1)) subs Φ x v) G ∧
          exprValue I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env (ints.map (·.1)) subs Φ x v) G =
            (ints.map fun i => c i.1 * Φ i.1 (substitutedValueAtWithPowers I P env subs x i.1 v)).sum) :
    SubstitutionHoldsForAllExponents I P x cs F G ints subs := by
  intro env hc t hF
  obtain ⟨c, y', h1, h2, h3⟩ := h env (L.allConditionsHold_of_conditions hc) t (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
  refine ⟨fun i hi => ⟨(h1 i hi).2.1.mono fun v hv g hg => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv g hg),
    (h1 i hi).2.2.mono fun w hw => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hw⟩, fun Φ hΦ =>
    ⟨h3.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv Φ).1, ?_⟩⟩
  have h4 := hasDerivAt_list_sum (f := fun i v => c i.1 * Φ i.1 (substitutedValueAtWithPowers I P env subs x i.1 v))
    (f' := fun i => c i.1 * (exprValue I P (Function.update env x (substitutedValueAtWithPowers I P env subs x i.1 t)) i.2 * y' i.1))
    ints fun i hi => by
      have := ((hΦ i hi).comp t (h1 i hi).1).const_mul (c i.1)
      rwa [(L.evalWithPowers_eq_exprValue_and_defined_iff _ i.2).1] at this
  rw [← h2, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1] at h4
  exact h4.congr_of_eventuallyEq (h3.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (hv Φ).2)

private theorem InterpretationLaws.substitution_term [CharZero 𝕜] (L : InterpretationLaws I P) {g g' H H' : Expr}
    (h1 : symbolicDerivative "x" [] g = some g') (h2 : exponentsAreFreeOfVariable "x" g = true) (h3 : symbolicDerivative "x" [] H = some H')
    (h4 : exponentsAreFreeOfVariable "x" H = true) (env : String → 𝕜) (t : 𝕜)
    (d1 : TermIsDefined I P (Function.update env "x" t) g) (d2 : IsDifferentiableTerm I P "x" (Function.update env "x" t) g)
    (d3 : TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H)
    (d4 : IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H) :
    HasDerivAt (fun v => exprValue I P (Function.update env "x" v) g) (exprValue I P (Function.update env "x" t) g') t ∧
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) g) ∧
      ∀ᶠ w in 𝓝 (exprValue I P (Function.update env "x" t) g), TermIsDefined I P (Function.update env "x" w) H :=
  have h := L.hasDerivAt_exprValue_of_symbolicDerivative g' h1 h2 env t d1 d2
  ⟨h.1, h.2, (L.hasDerivAt_exprValue_of_symbolicDerivative H' h3 h4 env _ d3 d4).2⟩

/-- `∫ F dx = c₁ (∫ H₁ dy)[y = g(x)] + c₂ (∫ H₂ dy)[y = g(x)]`. -/
private theorem InterpretationLaws.substitution_same_two [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition} {F G g g' H₁ H₁' H₂ H₂' : Expr}
    (hg : symbolicDerivative "x" [] g = some g') (hg' : exponentsAreFreeOfVariable "x" g = true)
    (h₁ : symbolicDerivative "x" [] H₁ = some H₁') (h₁' : exponentsAreFreeOfVariable "x" H₁ = true)
    (h₂ : symbolicDerivative "x" [] H₂ = some H₂') (h₂' : exponentsAreFreeOfVariable "x" H₂ = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F) → ∃ c₁ c₂ : 𝕜,
        (TermIsDefined I P (Function.update env "x" t) g ∧ IsDifferentiableTerm I P "x" (Function.update env "x" t) g) ∧
        (TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₁ ∧
          IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₁) ∧
        (TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₂ ∧
          IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₂) ∧
        exprValue I P (Function.update env "x" t) F =
          c₁ * (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₁ *
            exprValue I P (Function.update env "x" t) g') +
          c₂ * (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H₂ *
            exprValue I P (Function.update env "x" t) g') ∧
        ∀ v z₁ z₂ : 𝕜,
          TermIsDefined I P (Function.update (Function.update (Function.update env "I1" z₁) "I2" z₂) "x" v) G ∧
          exprValue I P (Function.update (Function.update (Function.update env "I1" z₁) "I2" z₂) "x" v) G =
            c₁ * z₁ + c₂ * z₂) :
    SubstitutionHoldsForAllExponents I P "x" cs F G [("I1", H₁), ("I2", H₂)] [("I1", g), ("I2", g)] := by
  refine L.substitution_terms fun env hc t hF => ?_
  obtain ⟨c₁, c₂, ⟨d1, d2⟩, ⟨d3, d4⟩, ⟨d5, d6⟩, hv, hG⟩ := h env hc t hF
  have e1 : ∀ v, substitutedValueAtWithPowers I P env [("I1", g), ("I2", g)] "x" "I1" v = exprValue I P (Function.update env "x" v) g :=
    fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ g).1
  have e2 : ∀ v, substitutedValueAtWithPowers I P env [("I1", g), ("I2", g)] "x" "I2" v = exprValue I P (Function.update env "x" v) g :=
    fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ g).1
  have T1 := L.substitution_term hg hg' h₁ h₁' env t d1 d2 d3 d4
  have T2 := L.substitution_term hg hg' h₂ h₂' env t d1 d2 d5 d6
  refine ⟨fun n => if n = "I1" then c₁ else c₂, fun _ => exprValue I P (Function.update env "x" t) g', ?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [funext e1]; exact T1.1
    · exact T1.2.1.mono fun v hv g₁ hg₁ => Option.some.inj (show some g = some g₁ from hg₁) ▸ hv
    · rw [e1]; exact T1.2.2
    · rw [funext e2]; exact T2.1
    · exact T2.2.1.mono fun v hv g₁ hg₁ => Option.some.inj (show some g = some g₁ from hg₁) ▸ hv
    · rw [e2]; exact T2.2.2
  · simp [e1, e2, hv]
  · refine .of_forall fun v Φ => ?_
    have he : assignmentWithSubstitutedIntegralValuesWithPowers I P env ([("I1", H₁), ("I2", H₂)].map (·.1)) [("I1", g), ("I2", g)] Φ "x" v =
        Function.update (Function.update (Function.update env "I1" (Φ "I1" (exprValue I P (Function.update env "x" v) g)))
          "I2" (Φ "I2" (exprValue I P (Function.update env "x" v) g))) "x" v := by
      funext n
      by_cases hx : n = "x"
      · subst hx; simp [assignmentWithSubstitutedIntegralValuesWithPowers]
      by_cases h1 : n = "I1"
      · subst h1; simp [assignmentWithSubstitutedIntegralValuesWithPowers, e1]
      by_cases h2 : n = "I2"
      · subst h2; simp [assignmentWithSubstitutedIntegralValuesWithPowers, e2]
      simp [assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne, hx, h1, h2]
    rw [he]
    simpa [e1, e2] using hG v _ _

/-! ### The quotient `y = G / M` with `G ^ 2 = g v`, `M ^ 2 = 1 + u`, and `u ^ 2 + v ^ 2 = 1` -/

section Quotient

variable {K : Type} [Field K] [CharZero K] {u v g G M f : K}

omit [CharZero K] in
private theorem root_quotient_sq (hG : G ^ 2 = g * v) (hM : M ^ 2 = 1 + u) :
    (G * M⁻¹) ^ 2 = g * v * (1 + u)⁻¹ := by
  rw [mul_pow, inv_pow, hG, hM]

private theorem root_quotient_fourth (M0 : M ≠ 0) (hG : G ^ 2 = g * v) (hM : M ^ 2 = 1 + u)
    (q : u ^ 2 + v ^ 2 = 1) : (G * M⁻¹) ^ 4 = g ^ 2 * (1 - u) * (1 + u)⁻¹ := by
  have W0 : 1 + u ≠ 0 := hM ▸ pow_ne_zero 2 M0
  rw [show (G * M⁻¹) ^ 4 = ((G * M⁻¹) ^ 2) ^ 2 by ring, root_quotient_sq hG hM]
  linear_combination (norm := (field_simp; ring)) g ^ 2 * ((1 + u) ^ 2)⁻¹ * q

private theorem root_quotient_radicand (g0 : g ≠ 0) (M0 : M ≠ 0) (hG : G ^ 2 = g * v) (hM : M ^ 2 = 1 + u)
    (q : u ^ 2 + v ^ 2 = 1) : 1 + -1 * (G * M⁻¹) ^ 4 * (g ^ 2)⁻¹ = 2 * u * (1 + u)⁻¹ := by
  have W0 : 1 + u ≠ 0 := hM ▸ pow_ne_zero 2 M0
  rw [root_quotient_fourth M0 hG hM q]
  field_simp
  ring

private theorem root_quotient_deriv (g0 : g ≠ 0) (v0 : v ≠ 0) (M0 : M ≠ 0) (hM : M ^ 2 = 1 + u)
    (q : u ^ 2 + v ^ 2 = 1) :
    2⁻¹ * (G * (g * v)⁻¹) * (g * (-u * f)) * M⁻¹ +
      G * (-1 * M ^ (-2 : ℤ) * (2⁻¹ * (M * (1 + u)⁻¹) * (v * f))) = -(f * G) * (2 * M * v)⁻¹ := by
  have W0 : 1 + u ≠ 0 := hM ▸ pow_ne_zero 2 M0
  have h : M ^ (-2 : ℤ) = (1 + u)⁻¹ := by rw [← hM, zpow_neg]; norm_cast
  rw [h]
  linear_combination (norm := (field_simp; ring)) -(f * G) * (2 * M * v * (1 + u))⁻¹ * q -
    f * v * G * (2 * (1 + u) ^ 2 * M)⁻¹ * hM

end Quotient

end OSR.Toolkit

namespace OSR.Rubi

private theorem one_add_mem_slitPlane_of_root_defined {z : ℂ}
    (h : FieldInterpretation.complex.rootDefined z 2) : 1 + z ∈ Complex.slitPlane := by
  rcases h.2 with h | rfl
  · rcases h with h | h
    · exact .inl (by simp [Complex.add_re]; linarith)
    · exact .inr (by simpa [Complex.add_im] using h)
  · simp

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

/-- RUBI 4.1.2.2, Toolkit.Statements.Helpers.integrationRecovered_source rule 73 (OSR legacy ID)., off the branch cut of 1 + sin(e + f x) -/
theorem rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) (Q : ShiftedRootQuotientLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.conditions rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.body F' [((.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.conditions F' rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.result rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.integrals rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution] at hc hF hz hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨-, g0, f0, -, -⟩ := hc
  obtain ⟨rG, rS, hS⟩ := hF
  have q := L.fn.sq (e + f * x)
  have S0 := left_ne_zero_of_mul hS
  have B0 := right_ne_zero_of_mul hS
  have W0 := L.pow.ne_zero _ _ hz
  have rM := L.root_of_half _ _ 1 hz (by norm_num)
  have M0 := L.root_ne_zero rM W0
  have V0 : g * I.cos (e + f * x) ≠ 0 := by
    have := T.cos_factor_ne_zero (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1)
      (by simpa using g0) (.inl f0)
    rwa [zero_add] at this
  have c0 := right_ne_zero_of_mul V0
  have RS := L.root_sq _ rS
  have s0 : I.sin (e + f * x) ≠ 0 := RS ▸ pow_ne_zero 2 S0
  have RG := L.root_sq _ rG
  have RM := L.root_sq _ rM
  obtain ⟨r2, T0⟩ := L.root_of_pos _ Q.two
  have T0 := L.root_ne_zero r2 T0
  obtain ⟨rR, hR⟩ := Q.quotient _ rS s0 rM W0
  have eD : (a + b) * g ^ 2 + (a + -1 * b) * (I.root (g * I.cos (e + f * x)) 2 * (I.root (1 + I.sin (e + f * x)) 2)⁻¹) ^ 4 =
      2 * g ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.sin (e + f * x))⁻¹ := by
    rw [root_quotient_fourth M0 RG RM q]
    field_simp
    ring
  rw [root_quotient_radicand g0 M0 RG RM q, eD, root_quotient_deriv g0 c0 M0 RM q, root_quotient_sq RG RM]
  have R0 : I.root (2 * I.sin (e + f * x) * (1 + I.sin (e + f * x))⁻¹) 2 ≠ 0 := left_ne_zero_of_mul (hR ▸ mul_ne_zero T0 S0)
  have D0 : 2 * g ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.sin (e + f * x))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 g0)) B0) (inv_ne_zero W0)
  have n4 : (-4 : 𝕜) ≠ 0 := by norm_num
  refine ⟨⟨⟨rG, rM, M0⟩, V0, W0⟩, ⟨⟨pow_ne_zero 2 g0, rR⟩, mul_ne_zero D0 R0⟩, ⟨⟨⟨n4, r2⟩, g0⟩, f0⟩, ?_, .inl ?_⟩
  · rw [(eq_mul_inv_iff_mul_eq₀ M0).2 hR]
    generalize I.root (g * I.cos (e + f * x)) 2 = G at *
    generalize I.root (1 + I.sin (e + f * x)) 2 = M at *
    generalize I.root (I.sin (e + f * x)) 2 = S at *
    generalize I.root 2 2 = Z at *
    generalize I.sin (e + f * x) = s at *
    generalize I.cos (e + f * x) = c at *
    field_simp
    ring
  · exact mul_ne_zero (L.root_ne_zero rG V0) (inv_ne_zero hS)

/-- Instance over both fields: `a = 2`, `b = g = f = 1`, and `e = π/4`, near `x = 0`. -/
theorem rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_real : rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.HoldsForAllExponents .real := by
  refine rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_of_laws
    InterpretationLaws.real TrigLawsNearPoint.real shiftedRootQuotientLaws_real nonzeroDerivativeMapsAreOpen_real ?_
  intro env hc x hF
  refine ⟨hF, rfl, fun z hz => ?_⟩
  obtain rfl := List.mem_singleton.1 hz
  have h1 := hF.self_of_nhds
  slope_values [rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution] at h1 ⊢
  have hz0 := (real_root_defined_two _).1 h1.2.1
  exact .inl (by change 0 < 1 + Real.sin _; change 0 ≤ Real.sin _ at hz0; linarith)

theorem rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_complex : rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution.HoldsForAllExponents .complex := by
  refine rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution_holds_of_laws
    InterpretationLaws.complex TrigLawsNearPoint.complex shiftedRootQuotientLaws_complex nonzeroDerivativeMapsAreOpen_complex ?_
  intro env hc x hF
  refine ⟨hF, rfl, fun z hz => ?_⟩
  obtain rfl := List.mem_singleton.1 hz
  have h1 := hF.self_of_nhds
  slope_values [rubi04_01_02_02Rule075SqrtCosOverProductOfSqrtSinAndLinearInSinSubstitution] at h1 ⊢
  exact .inl (one_add_mem_slitPlane_of_root_defined h1.2.1)

/-- The discriminant root in the coefficient and residual integrands must be defined and nonzero. -/
def rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot : CalculusRule := { rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution with
  id := "integration.rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot"
  conditions := rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution.conditions ++
    [.ne (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
      (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)] }

theorem rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) (Q : ShiftedRootQuotientLaws I) (_hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.conditions rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.body F' [((.app2 .add (.int 1) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.conditions F' rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.result rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.integrals rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.substs := by
  refine L.substitution_same_two (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) fun env hc x hF' => ?_
  obtain ⟨hN, hv, hz⟩ := hB env hc x hF'
  rw [hv]
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot, rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution, List.cons_append, List.nil_append] at hc
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot] at hc hF hz hN ⊢
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution] at hc hF hz hN ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, d0, f0, a0, -, rq, q0⟩ := hc
  obtain ⟨rG, rS, hS⟩ := hF
  have q' := L.fn.sq (e + f * x)
  have q : I.cos (e + f * x) ^ 2 + I.sin (e + f * x) ^ 2 = 1 := by rw [add_comm]; exact q'
  have S0 := left_ne_zero_of_mul hS
  have B0 := right_ne_zero_of_mul hS
  have W0 := L.pow.ne_zero _ _ hz
  have rM := L.root_of_half _ _ 1 hz (by norm_num)
  have M0 := L.root_ne_zero rM W0
  have V0 : d * I.sin (e + f * x) ≠ 0 := by
    have := T.add_mul_sin_linear_ne_zero (a := 0) (b := d) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1)
      (by simpa using d0) (.inl f0)
    rwa [zero_add] at this
  have s0 := right_ne_zero_of_mul V0
  have RS := L.root_sq _ rS
  have c0 : I.cos (e + f * x) ≠ 0 := RS ▸ pow_ne_zero 2 S0
  have RG := L.root_sq _ rG
  have RM := L.root_sq _ rM
  have Rq := L.root_sq _ rq
  obtain ⟨r2, T0⟩ := L.root_of_pos _ Q.two
  have T0 := L.root_ne_zero r2 T0
  obtain ⟨rR, hR⟩ := Q.quotient _ rS c0 rM W0
  have eR := root_quotient_radicand d0 M0 RG RM q
  have eY := root_quotient_sq RG RM
  have ed : 2⁻¹ * (I.root (d * I.sin (e + f * x)) 2 * (d * I.sin (e + f * x))⁻¹) * (d * (I.cos (e + f * x) * f)) *
        (I.root (1 + I.cos (e + f * x)) 2)⁻¹ + I.root (d * I.sin (e + f * x)) 2 *
        (-1 * I.root (1 + I.cos (e + f * x)) 2 ^ (-2 : ℤ) * (2⁻¹ * (I.root (1 + I.cos (e + f * x)) 2 * (1 + I.cos (e + f * x))⁻¹) *
          (-I.sin (e + f * x) * f))) = f * I.root (d * I.sin (e + f * x)) 2 * (2 * I.root (1 + I.cos (e + f * x)) 2 * I.sin (e + f * x))⁻¹ := by
    have := root_quotient_deriv (G := I.root (d * I.sin (e + f * x)) 2) (f := -f) d0 s0 M0 RM q
    rw [show I.cos (e + f * x) * f = -I.cos (e + f * x) * -f by ring, show -I.sin (e + f * x) * f = I.sin (e + f * x) * -f by ring, this]
    ring
  have R0 : I.root (2 * I.cos (e + f * x) * (1 + I.cos (e + f * x))⁻¹) 2 ≠ 0 := left_ne_zero_of_mul (hR ▸ mul_ne_zero T0 S0)
  have K0 : 2 * I.cos (e + f * x) * (1 + I.cos (e + f * x))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c0) (inv_ne_zero W0)
  have eP : (d * (b + I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹)) *
      (d * (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹)) =
      2 * a * d ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.cos (e + f * x))⁻¹ := by
    linear_combination (norm := (field_simp; ring)) -(d ^ 2) * Rq + a ^ 2 * d ^ 2 * ((1 + I.cos (e + f * x)) ^ 2)⁻¹ * q
  have P0 : 2 * a * d ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.cos (e + f * x))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero a0) (pow_ne_zero 2 d0)) B0) (inv_ne_zero W0)
  have D1 := left_ne_zero_of_mul (eP ▸ P0)
  have D2 := right_ne_zero_of_mul (eP ▸ P0)
  have fq := mul_ne_zero f0 q0
  rw [eR, eY, ed, (eq_mul_inv_iff_mul_eq₀ M0).2 hR]
  have R1 := mul_ne_zero (mul_ne_zero T0 S0) (inv_ne_zero M0)
  refine ⟨2 * I.root 2 2 * d * (b + I.root (-1 * a ^ 2 + b ^ 2) 2) * (f * I.root (-1 * a ^ 2 + b ^ 2) 2)⁻¹,
    -1 * 2 * I.root 2 2 * d * (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) * (f * I.root (-1 * a ^ 2 + b ^ 2) 2)⁻¹,
    ⟨⟨rG, rM, M0⟩, V0, W0⟩, ⟨⟨⟨rq, pow_ne_zero 2 d0, rR⟩, mul_ne_zero D1 R1⟩, K0⟩,
    ⟨⟨⟨rq, pow_ne_zero 2 d0, rR⟩, mul_ne_zero D2 R1⟩, K0⟩, ?_, fun _ _ => ⟨⟨⟨⟨r2, rq⟩, rq, fq⟩, ⟨r2, rq⟩, rq, fq⟩, rfl⟩⟩
  have hk : (b + I.root (-1 * a ^ 2 + b ^ 2) 2) * (d * (b + I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹))⁻¹ -
      (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) * (d * (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹))⁻¹ =
      2 * a * I.root (-1 * a ^ 2 + b ^ 2) 2 * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹) *
        (2 * a * d ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.cos (e + f * x))⁻¹)⁻¹ := by
    rw [← eP]
    generalize d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹ = Y at *
    generalize I.root (-1 * a ^ 2 + b ^ 2) 2 = r at *
    have h1 : (d * (b + r) + a * Y) * (d * (b + r) + a * Y)⁻¹ = 1 := mul_inv_cancel₀ D1
    have h2 : (d * (b + -1 * r) + a * Y) * (d * (b + -1 * r) + a * Y)⁻¹ = 1 := mul_inv_cancel₀ D2
    rw [mul_inv]
    linear_combination (-(b + r) * (d * (b + r) + a * Y)⁻¹) * h2 + (b + -1 * r) * (d * (b + -1 * r) + a * Y)⁻¹ * h1
  have h3 : I.root (d * I.sin (e + f * x)) 2 * (I.root (I.cos (e + f * x)) 2 * (a + b * I.sin (e + f * x)))⁻¹ =
      2 * I.root 2 2 * d * (f * I.root (-1 * a ^ 2 + b ^ 2) 2)⁻¹ * (2 * a * I.root (-1 * a ^ 2 + b ^ 2) 2 * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹) *
        (2 * a * d ^ 2 * (a + b * I.sin (e + f * x)) * (1 + I.cos (e + f * x))⁻¹)⁻¹) *
        ((I.root 2 2 * I.root (I.cos (e + f * x)) 2 * (I.root (1 + I.cos (e + f * x)) 2)⁻¹)⁻¹ *
        (f * I.root (d * I.sin (e + f * x)) 2 * (2 * I.root (1 + I.cos (e + f * x)) 2 * I.sin (e + f * x))⁻¹)) := by
    generalize I.root (-1 * a ^ 2 + b ^ 2) 2 = r at *
    field_simp
  rw [h3, ← hk]
  generalize I.root 2 2 * I.root (I.cos (e + f * x)) 2 * (I.root (1 + I.cos (e + f * x)) 2)⁻¹ = R at *
  generalize d * (b + I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹) = E1 at *
  generalize d * (b + -1 * I.root (-1 * a ^ 2 + b ^ 2) 2) + a * (d * I.sin (e + f * x) * (1 + I.cos (e + f * x))⁻¹) = E2 at *
  ring

/-- Instance over both fields: `a = d = f = 1`, `b = 2`, and `e = π/4`, near `x = 0`. -/
theorem rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_real : rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.HoldsForAllExponents .real := by
  refine rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_of_laws
    InterpretationLaws.real TrigLawsNearPoint.real shiftedRootQuotientLaws_real nonzeroDerivativeMapsAreOpen_real ?_
  intro env hc x hF
  refine ⟨hF, rfl, fun z hz => ?_⟩
  obtain rfl := List.mem_singleton.1 hz
  have h1 := hF.self_of_nhds
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot] at h1 ⊢
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution] at h1 ⊢
  have hz0 := (real_root_defined_two _).1 h1.2.1
  exact .inl (by change 0 < 1 + Real.cos _; change 0 ≤ Real.cos _ at hz0; linarith)

theorem rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_complex : rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot.HoldsForAllExponents .complex := by
  refine rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_of_laws
    InterpretationLaws.complex TrigLawsNearPoint.complex shiftedRootQuotientLaws_complex nonzeroDerivativeMapsAreOpen_complex ?_
  intro env hc x hF
  refine ⟨hF, rfl, fun z hz => ?_⟩
  obtain rfl := List.mem_singleton.1 hz
  have h1 := hF.self_of_nhds
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot] at h1 ⊢
  slope_values [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution] at h1 ⊢
  exact .inl (one_add_mem_slitPlane_of_root_defined h1.2.1)

end OSR.Rubi

end
