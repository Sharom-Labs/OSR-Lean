module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02_02.Lemmas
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
def rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate : CalculusRule := { rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion with
  id := rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "n"))), (.int (.app2 .mul (.int 2) (.var "p"))), (.gt (.var "p") (.int 1))] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion_integrand_eq_result_algebraically (a b _d g s c w v : ℝ) (hb : b ≠ 0) (hL : a+b*s ≠ 0) (circle : c^2=1-s^2) :
    (((w*(g*c)^2)*v)*((a+(b*s)))⁻¹) =
      ((((g^2)*((b^2))⁻¹)*((w*v)*(a+(((-1)*b)*s))))+((-1)*((((g^2)*((a^2)+((-1)*(b^2))))*((b^2))⁻¹)*((w*v)*((a+(b*s)))⁻¹)))) := by
  simp only [mul_pow,circle]
  generalize heL : a+b*s = L at hL ⊢
  field_simp [hb, hL]
  subst L
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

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

end

section
open OSR OSR.Calculus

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

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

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

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents
