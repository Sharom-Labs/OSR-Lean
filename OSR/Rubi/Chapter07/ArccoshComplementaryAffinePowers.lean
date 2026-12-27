module

public import OSR.Rubi.Chapter07.Section07_02_03.StatedRules001To025
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
import OSR.FractionalPower.LiteralPowers
import Mathlib.Tactic.LinearCombination

/-! # Combining equal powers of complementary affine factors -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem real_pow_mul_of_defined {u v p : ℝ}
    (hu : PowerExtension.real.powDefined u p) (hv : PowerExtension.real.powDefined v p) :
    PowerExtension.real.powDefined (u * v) p ∧
      PowerExtension.real.pow (u * v) p =
        PowerExtension.real.pow u p * PowerExtension.real.pow v p := by
  change (0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)) at hu
  change (0 < v ∨ (v ≠ 0 ∧ ∃ k : ℤ, p = k)) at hv
  change (0 < u * v ∨ (u * v ≠ 0 ∧ ∃ k : ℤ, p = k)) ∧
    Real.rpow (u * v) p = Real.rpow u p * Real.rpow v p
  have hu0 := hu.elim ne_of_gt And.left
  have hv0 := hv.elim ne_of_gt And.left
  by_cases h : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := h
    refine ⟨Or.inr ⟨mul_ne_zero hu0 hv0, k, rfl⟩, ?_⟩
    change (u * v) ^ (k : ℝ) = u ^ (k : ℝ) * v ^ (k : ℝ)
    simp only [Real.rpow_intCast, mul_zpow]
  · have hu' := hu.resolve_right fun H => h H.2
    have hv' := hv.resolve_right fun H => h H.2
    exact ⟨Or.inl (mul_pos hu' hv'), Real.mul_rpow hu'.le hv'.le⟩

/-- Combine the two equal real powers without requiring an integer exponent. -/
def rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers : CalculusRule :=
  { rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting with
    id := "integration.rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1"))
      (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)]
    description := "Combine complementary affine factors at any defined real power" }

theorem rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers_holds_real :
    rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.HoldsForAllExponents .real := by
  show ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.conditions rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.body rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.result rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.integrals
  intro env hcs t hF
  simp [rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers, rubi07_02_03Rule001TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2,
    env "e1" = e1, env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [PowerDerivativeLaws.real.pow_two] at *
  obtain ⟨⟨hu, hv⟩, hA, hN⟩ := hF
  have hq (x : ℝ) : d1 * d2 + e1 * e2 * x ^ 2 = (d1 + e1 * x) * (d2 + e2 * x) := by
    linear_combination -x * hcs
  have hd : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (d1 * d2 + e1 * e2 * x ^ 2) p :=
    (hu.and hv).mono fun x ⟨hx, hy⟩ => by rw [hq]; exact (real_pow_mul_of_defined hx hy).1
  refine ⟨by tauto, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  rw [hq, (real_pow_mul_of_defined hu.self_of_nhds hv.self_of_nhds).2]

/-- Combine the two equal real powers without requiring an integer exponent. -/
def rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers : CalculusRule :=
  { rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting with
    id := "integration.rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1"))
      (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)]
    description := "Combine complementary affine factors at any defined real power" }

theorem rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers_holds_real :
    rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.HoldsForAllExponents .real := by
  show ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.conditions rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.body rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.result rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers.integrals
  intro env hcs t hF
  simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingWithDefinedRealPowers, rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2,
    env "e1" = e1, env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [PowerDerivativeLaws.real.pow_two] at *
  obtain ⟨⟨⟨hW, hu⟩, hv⟩, hA, hN⟩ := hF
  have hq (x : ℝ) : d1 * d2 + e1 * e2 * x ^ 2 = (d1 + e1 * x) * (d2 + e2 * x) := by
    linear_combination -x * hcs
  have hd : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (d1 * d2 + e1 * e2 * x ^ 2) p :=
    (hu.and hv).mono fun x ⟨hx, hy⟩ => by rw [hq]; exact (real_pow_mul_of_defined hx hy).1
  refine ⟨by tauto, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  rw [hq, (real_pow_mul_of_defined hu.self_of_nhds hv.self_of_nhds).2]; ring

end OSR.Rubi
