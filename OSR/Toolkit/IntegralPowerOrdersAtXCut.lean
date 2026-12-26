module

public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Product orders on the cut of `x`

At a defined point on the cut, `x^n` forces `n` to be integral. If `n*p` is
integral, subtracting `n*k` for an integer `k` leaves the order integral.
-/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

variable {E : HeadInterpretation ℂ} {x n p k : ℂ}

/-- A defined variable-order power on the cut has nonzero base and integer exponent. -/
theorem complex_power_on_cut {x p : ℂ} (hx : x ∉ Complex.slitPlane)
    (hd : (PowerExtension.complexWithHeads E).powDefined x p) : x ≠ 0 ∧ ∃ j : ℤ, p = j :=
  hd.resolve_left hx

/-- Definedness of the shifted product order and its two residual forms. -/
theorem complex_product_power_on_x_cut (hx : x ∉ Complex.slitPlane)
    (hn : (PowerExtension.complexWithHeads E).powDefined x n)
    (hnp : ∃ j : ℤ, n * p = j) (hk : ∃ j : ℤ, k = j) :
    let P := PowerExtension.complexWithHeads E
    P.powDefined x (n * (p + -1 * k)) ∧ P.powDefined x (n * p) ∧ P.powDefined x (-1 * n * p) ∧
      ∀ m, P.powDefined x m → P.powDefined x (m + -1 * n * p) := by
  dsimp only
  obtain ⟨hnz, i, hi⟩ := complex_power_on_cut hx hn
  obtain ⟨j, hj⟩ := hnp
  obtain ⟨z, rfl⟩ := hk
  have hp' : n * (p + -1 * (z : ℂ)) = ((j - i*z : ℤ):ℂ) := by
    rw [mul_add, ← mul_assoc, mul_neg, mul_one, hj, hi]
    push_cast; ring
  have hp'' : -1 * n * p = ((-j : ℤ):ℂ) := by rw [mul_assoc, hj]; simp
  refine ⟨Or.inr ⟨hnz, _, hp'⟩, Or.inr ⟨hnz, j, hj⟩, Or.inr ⟨hnz, _, hp''⟩, ?_⟩
  intro m hm
  rw [hp'']
  exact (InterpretationLaws.complexWithHeads E).pow.shift_defined x m (-j) hm

end OSR.Toolkit
