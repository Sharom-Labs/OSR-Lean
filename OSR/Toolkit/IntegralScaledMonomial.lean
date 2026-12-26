module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Pulling an integral monomial scale out of a power -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Shifting an integral order by an integral parameter keeps the three
factor powers defined and preserves the scaled monomial after cancellation. -/
theorem InterpretationLaws.integral_scaled_monomial_shift (L : InterpretationLaws I P)
    {c x m : 𝕜} (hm : ∃ n : ℤ, m = n) (h : P.powDefined (c * x) m) (k : ℤ) :
    P.powDefined c ↑k ∧ P.powDefined (c * x) (m + -1 * ↑k) ∧
      P.powDefined x (m + -1 * ↑k) ∧ P.powDefined x m ∧
      P.pow c ↑k * P.pow (c * x) (m + -1 * ↑k) * (P.pow x (m + -1 * ↑k))⁻¹ * P.pow x m =
        P.pow (c * x) m := by
  obtain ⟨n, rfl⟩ := hm
  have hu := L.pow.ne_zero _ _ h
  have hc := left_ne_zero_of_mul hu
  have hx := right_ne_zero_of_mul hu
  rw [show (n : 𝕜) + -1 * (k : 𝕜) = ((n - k : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨L.pow.int_defined _ _ hc, L.pow.int_defined _ _ hu, L.pow.int_defined _ _ hx,
    L.pow.int_defined _ _ hx, ?_⟩
  simp only [L.pow.pow_int, mul_zpow]
  have e : c ^ k * c ^ (n - k) = c ^ n := by rw [← zpow_add₀ hc]; congr 1; omega
  rw [← e]
  field_simp

end OSR.Toolkit
