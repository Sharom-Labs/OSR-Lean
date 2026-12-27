module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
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
def rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders : CalculusRule :=
  { rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution with
    id := "integration.rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders"
    conditions := .int (.var "m") :: .int (.var "n") :: rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders.heads : List HeadSemantics := rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution.heads

theorem rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders.heads rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders.heads, rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders, rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, and_true] at hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at hc hF ⊢
  obtain ⟨hm, hn⟩ := hc
  obtain ⟨ω, hω⟩ := L.eventually_scaled_pow_reciprocal_of_int (e := g) hm
    (hF.mono fun v hv => by simp only [hv])
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := L.alg.ne_zero _ _ w1
  have hu : (PowerExtension.complexWithHeads E).powDefined (g * v) m := by simp only [hv]
  have e0 : g ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := L.pow_add_two w1
  obtain ⟨d0, f0⟩ := L.pow_reciprocal_neg_of_int v0 hn (q := -1 * n) (by ring)
  rw [w2, w5]
  generalize (PowerExtension.complexWithHeads E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders_instance :
    IntegralCutPointInstance rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution.offCutComplex.head! scaledPolynomialEnv (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals
    integral_cut_point_values [rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitutionIntegralXOrders, rubi01_01_03_06Rule023XPowerTimesThreeBinomialPowersSubstitution] <;>
    norm_num [scaledPolynomialEnv, Complex.cpow_ofNat, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
