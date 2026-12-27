module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Toolkit
import OSR.Rubi.Chapter07.ArccoshComplementaryAffinePowers

/-! # Combining complementary affine powers -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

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
