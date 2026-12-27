module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules032To047WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- The extra guard licenses the explicit reciprocal in the original result. -/
def rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1)), (.or (.gt (.int (-1)) (.var "n")) (.eq (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))), (.or (.gt (.int (-1)) (.var "n")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))))] ++ [.ne (.app2 .mul (.var "a") (.var "b")) (.int 0)] }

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

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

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

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "b")) (.int 0))]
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
    rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "b")) (.int 0))]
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
    rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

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
