module

public import OSR.Toolkit.FactorSlope

@[expose] public section

/-! # Factoring powers of hyperbolic functions of a logarithm

If `k` and `k*p` are integral, the powers of the coordinate in the factor are
analytic wherever they are defined. If `p` is integral, the factor can instead
be simplified pointwise, even when the underlying `x^k` jumps.
-/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

private theorem scaled_power_slope {E : HeadInterpretation ℂ} {a k t : ℂ}
    (ha : a ≠ 0) (hk : (PowerExtension.complexWithHeads E).powDefined t k) :
    HasLogarithmicDerivativeAt (fun v : ℂ => a * v ^ k) (k * t⁻¹) t := by
  have L := InterpretationLaws.complexWithHeads E
  have hv : HasLogarithmicDerivativeAt (fun v : ℂ => v) t⁻¹ t := by
    simpa only [one_mul] using
      (HasLogarithmicDerivativeAt.of_deriv (hasDerivAt_id' t) (L.pow.ne_zero _ _ hk))
  exact ((HasLogarithmicDerivativeAt.const ha t).mul (hv.pow L hk)).congr_logarithmic_derivative (zero_add _)

/-- The normalized power of an analytic product `a*x^k*W`. -/
theorem hasDerivAt_normalized_coordinate_product_zero {E : HeadInterpretation ℂ} {a k p t l : ℂ} {W : ℂ → ℂ}
    (ha : a ≠ 0) (hk : (PowerExtension.complexWithHeads E).powDefined t k)
    (hkp : (PowerExtension.complexWithHeads E).powDefined t (k * p)) (hW : HasLogarithmicDerivativeAt W l t)
    (hw : (PowerExtension.complexWithHeads E).powDefined (W t) p)
    (hs : (PowerExtension.complexWithHeads E).powDefined (a * t ^ k * W t) p) :
    HasDerivAt (fun v : ℂ => (a * v ^ k * W v) ^ p * (v ^ (k * p) * W v ^ p)⁻¹) 0 t := by
  have L := InterpretationLaws.complexWithHeads E
  have hx := scaled_power_slope (a := a) ha hk
  have hy := scaled_power_slope (a := 1) one_ne_zero hkp
  have hi : HasLogarithmicDerivativeAt (fun v : ℂ => v ^ (k * p)) (k * p * t⁻¹) t := by
    simpa only [one_mul] using hy
  exact (((hx.mul hW).pow L hs).mul (hi.mul (hW.pow L hw)).inv).hasDerivAt_zero (by ring)

/-- The reciprocal analogue of `hasDerivAt_normalized_coordinate_product_zero`. -/
theorem hasDerivAt_normalized_coordinate_reciprocal_zero {E : HeadInterpretation ℂ} {a k p t l : ℂ} {W : ℂ → ℂ}
    (ha : a ≠ 0) (hk : (PowerExtension.complexWithHeads E).powDefined t k)
    (hkp : (PowerExtension.complexWithHeads E).powDefined t (-(k * p))) (hW : HasLogarithmicDerivativeAt W l t)
    (hw : (PowerExtension.complexWithHeads E).powDefined (W t) p)
    (hs : (PowerExtension.complexWithHeads E).powDefined (a * t ^ k * W t)⁻¹ p) :
    HasDerivAt (fun v : ℂ => ((a * v ^ k * W v)⁻¹) ^ p * W v ^ p * (v ^ (-(k * p)))⁻¹) 0 t := by
  have L := InterpretationLaws.complexWithHeads E
  have hx := scaled_power_slope (a := a) ha hk
  have hy := scaled_power_slope (a := 1) one_ne_zero hkp
  have hi : HasLogarithmicDerivativeAt (fun v : ℂ => v ^ (-(k * p))) (-(k * p) * t⁻¹) t := by
    simpa only [one_mul] using hy
  exact ((((hx.mul hW).inv.pow L hs).mul (hW.pow L hw)).mul hi.inv).hasDerivAt_zero (by ring)

/-- At integer outer order the factor is constant pointwise; `z^k` need not be analytic. -/
theorem normalized_coordinate_product_at_int {a z w k : ℂ} (j : ℤ) (hz : z ≠ 0) (hw : w ≠ 0) :
    (a * z ^ k * w) ^ (j : ℂ) * (z ^ (k * (j : ℂ)) * w ^ (j : ℂ))⁻¹ = a ^ j := by
  rw [Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_mul_int, mul_zpow, mul_zpow]
  field_simp [zpow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))]

/-- At integer outer order the reciprocal factor is constant pointwise. -/
theorem normalized_coordinate_reciprocal_at_int {a z w k : ℂ} (j : ℤ) (ha : a ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    ((a * z ^ k * w)⁻¹) ^ (j : ℂ) * w ^ (j : ℂ) * (z ^ (-(k * (j : ℂ))))⁻¹ = (a ^ j)⁻¹ := by
  rw [Complex.cpow_neg, Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_mul_int, inv_zpow, mul_zpow, mul_zpow]
  field_simp [zpow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))]

/-- The product identities are pointwise, even on the cut of the logarithm. -/
theorem hyperbolic_log_as_products {z a b d : ℂ} (hz : z ≠ 0) :
    let Y := (Complex.exp (2 * a * d) * z ^ (2 * (b * d)))⁻¹
    Complex.sinh (d * (a + b * Complex.log z)) = (Complex.exp (a * d) * 2⁻¹) * z ^ (b * d) * (1 - Y) ∧
      Complex.cosh (d * (a + b * Complex.log z)) = (Complex.exp (a * d) * 2⁻¹) * z ^ (b * d) * (1 + Y) := by
  dsimp only
  let T := d * (a + b * Complex.log z)
  have hX : Complex.exp (a * d) * z ^ (b * d) = Complex.exp T := by
    rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
    congr 1
    dsimp [T]
    ring
  have hY : Complex.exp (2 * a * d) * z ^ (2 * (b * d)) = Complex.exp T ^ 2 := by
    rw [← hX, mul_pow, ← Complex.exp_nat_mul, ← Complex.cpow_nat_mul]
    push_cast
    ring_nf
  rw [hY, Complex.sinh, Complex.cosh, Complex.exp_neg]
  change (_ - _) / 2 = _ ∧ (_ + _) / 2 = _
  rw [show Complex.exp (a * d) * 2⁻¹ * z ^ (b * d) = Complex.exp T / 2 by rw [← hX]; ring]
  have hn := Complex.exp_ne_zero T
  constructor <;> field_simp <;> ring

/-- The new base is differentiable when the doubled order is integral. -/
theorem logarithmic_derivative_hyperbolic_log_base {E : HeadInterpretation ℂ} {a k t ε : ℂ}
    (hk : (PowerExtension.complexWithHeads E).powDefined t (2 * k))
    (hn : 1 + ε * (Complex.exp (2 * a) * t ^ (2 * k))⁻¹ ≠ 0) :
    ∃ l, HasLogarithmicDerivativeAt (fun v : ℂ => 1 + ε * (Complex.exp (2 * a) * v ^ (2 * k))⁻¹) l t := by
  have h := (scaled_power_slope (Complex.exp_ne_zero (2 * a)) hk).inv
  exact ⟨_, HasLogarithmicDerivativeAt.of_deriv ((h.2.const_mul ε).const_add 1) hn⟩

end OSR.Toolkit
