module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules068To069OfCosPowerAndSinPowerAndLinearInSinByExpansion
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules070To072OfCosPowerAndSinPowerAndLinearInSinByExpansion
public import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules022To026WithPowersOfSecAndLinearInTan
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02_02.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules032To047WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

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

theorem rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion_holds_complex : rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion_holds_real : rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real
