module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.IntegralScaledPolynomialInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralReciprocalOrders
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Reciprocal substitution without a cut at integral orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The scaled monomial and the reflected powers of `x` need no cut at integral orders. -/
def rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders : CalculusRule :=
  { rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution with
    id := "integration.rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders"
    conditions := .int (.var "m") :: .int (.var "n") :: rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders.heads : List HeadSemantics := rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution.heads

theorem rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders.heads rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders.heads, rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders, rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, and_true] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [m] = k at hc ⊢
  obtain ⟨hm, hn, ⟨kd, j, rfl⟩, rfl⟩ := hc
  obtain ⟨ω, hω⟩ := L.eventually_scaled_pow_reciprocal_of_int (e := f) hm
    (hF.mono fun v hv => by simp only [hv])
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := L.alg.ne_zero _ _ w1
  have hu : (PowerExtension.complexWithHeads E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := L.pow_add_two w1
  obtain ⟨d0, f0⟩ := L.pow_reciprocal_neg_of_int v0 hn (q := -1 * n) (by ring)
  have hn2 : ∃ k : ℤ, 2 * n = k := by obtain ⟨k, rfl⟩ := hn; exact ⟨2 * k, by push_cast; ring⟩
  obtain ⟨d1, f1⟩ := L.pow_reciprocal_neg_of_int v0 hn2 (q := -2 * n) (by ring)
  obtain ⟨⟨g1, g2⟩, g3⟩ := L.zpow_mul_scaled_pow_mul_inv_pow j e0 v0 hu w1
  rw [w2, inv_mul_cancel_right₀ w3] at g3
  have g4 := L.pow.int_defined f j e0
  rw [L.pow.pow_int]
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [kd, g1, g2, g4, v0, not_false_eq_true, or_true, and_self], by linear_combination (-1) * g3⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

/-- The scaled monomial and the reflected powers of `x` need no cut at integral orders. -/
def rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders : CalculusRule :=
  { rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution with
    id := "integration.rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders"
    conditions := .int (.var "m") :: .int (.var "n") :: rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders.heads : List HeadSemantics := rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads

theorem rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders.heads rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders.heads, rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders, rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, and_true] at hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [m] = k at hc ⊢
  obtain ⟨hm, hn, ⟨kd, j, rfl⟩, rfl⟩ := hc
  obtain ⟨ω, hω⟩ := L.eventually_scaled_pow_reciprocal_of_int (e := f) hm
    (hF.mono fun v hv => by simp only [hv])
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := L.alg.ne_zero _ _ w1
  have hu : (PowerExtension.complexWithHeads E).powDefined (f * v) m := by simp only [hv]
  have e0 : f ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := L.pow_add_two w1
  obtain ⟨d0, f0⟩ := L.pow_reciprocal_neg_of_int v0 hn (q := -1 * n) (by ring)
  have hn2 : ∃ k : ℤ, 2 * n = k := by obtain ⟨k, rfl⟩ := hn; exact ⟨2 * k, by push_cast; ring⟩
  obtain ⟨d1, f1⟩ := L.pow_reciprocal_neg_of_int v0 hn2 (q := -2 * n) (by ring)
  obtain ⟨⟨g1, g2⟩, g3⟩ := L.zpow_mul_scaled_pow_mul_inv_pow j e0 v0 hu w1
  rw [w2, inv_mul_cancel_right₀ w3] at g3
  have g4 := L.pow.int_defined f j e0
  rw [L.pow.pow_int]
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨by simp only [kd, g1, g2, g4, v0, not_false_eq_true, or_true, and_self], by linear_combination (-1) * g3⟩, ?_, ?_⟩
  · simp only [hv, d0, d1, f0, f1, w4, w6, not_false_eq_true, and_self, or_true]
  · simp only [f0, f1]
    field_simp

theorem rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders_instance :
    IntegralCutPointInstance rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution.offCutComplex.head! scaledPolynomialEnv (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals
    integral_cut_point_values [rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitutionIntegralXOrders, rubi01_02_03_04Rule080XPowerTimesTwoBinomialPowersSubstitution] <;>
    norm_num [scaledPolynomialEnv, Complex.cpow_ofNat, intValue?_eq_some_iff]
  all_goals
    repeat' apply And.intro
  all_goals
    first | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨2, ?_⟩; norm_num)

theorem rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders_instance :
    IntegralCutPointInstance rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.offCutComplex.head! scaledPolynomialEnv (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals
    integral_cut_point_values [rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionIntegralXOrders, rubi01_02_03_04Rule079XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution] <;>
    norm_num [scaledPolynomialEnv, Complex.cpow_ofNat, intValue?_eq_some_iff]
  all_goals
    repeat' apply And.intro
  all_goals
    first | (refine ⟨1, ?_⟩; norm_num; done) | (refine ⟨2, ?_⟩; norm_num)

end OSR.Rubi
