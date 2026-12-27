module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules068To069OfCosPowerAndSinPowerAndLinearInSinByExpansion
public import OSR.Toolkit.Sine
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then 2 else if s = "n" then -2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion, rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -2 else if s = "n" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_01_02_02Rule072CosPowerTimesSinPowerOverLinearInSinExpansion, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_complex : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion_holds_complex : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion_holds_real : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate]) (by simp)
    rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate_holds_real_integer_exponents
