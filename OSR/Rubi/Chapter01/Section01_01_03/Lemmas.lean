module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Toolkit.ProportionalFactors

@[expose] public section
noncomputable section

/-! # Section 1.1.3: exponents of `x` with the sign changed -/

namespace OSR.Rubi.Section01_01_03

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `x^(-n)` is defined where `x^n` is. -/
theorem pow_defined_neg {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, -n = j := by
  rcases h with h | ⟨h, j, rfl⟩
  exacts [Or.inl h, Or.inr ⟨h, -j, by push_cast; ring⟩]

theorem reversed_binomial_ne_zero {x n a b : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j)
    (hq : a + b * x ^ n ≠ 0) : b + a * x ^ (-n) ≠ 0 := by
  rw [Toolkit.add_mul_rpow_neg_eq_inv_mul a b h]
  exact mul_ne_zero (inv_ne_zero (Toolkit.rpow_neg_eq_inv_and_rpow_ne_zero h).2) hq

/-- The integrand identity of 1.1.3.3 #2 and 1.1.3.4 #10, with `X = x^n`. -/
theorem zpow_mul_reversed_binomial_powers_eq {X a b c d : ℝ} (k l : ℤ) (hX : X ≠ 0) :
    X ^ (k + l) * (X⁻¹ * (a + b * X)) ^ k * (X⁻¹ * (c + d * X)) ^ l =
      (a + b * X) ^ k * (c + d * X) ^ l := by
  rw [mul_zpow, mul_zpow, zpow_add₀ hX, inv_zpow, inv_zpow]
  field_simp

end

end OSR.Rubi.Section01_01_03
