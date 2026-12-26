module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-! # A scaled reciprocal binomial at integral orders -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower

/-- The normalized base of `d + e*x^r` is nonzero when the source power exists and `e ≠ 0`.
At integral `q` and `K`, the extraction factor (including `e^K`) is the constant `e^q`. -/
theorem integral_scaled_reciprocal_binomial {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {x r d e q K : 𝕜} (hx : P.powDefined x r) (he : e ≠ 0)
    (hu : P.powDefined (d + e * P.pow x r) q)
    (hq : ∃ j : ℤ, q = j) (hK : ∃ k : ℤ, K = k) :
    let u := d + e * P.pow x r
    let v := 1 + d * P.pow x (-1*r) * e⁻¹
    let s := q + -1*K
    P.powDefined e K ∧ P.powDefined x (-1*r) ∧ P.powDefined x (r*q) ∧
      P.powDefined x ((-1*r)*s) ∧ P.powDefined u s ∧ P.powDefined v s ∧ P.powDefined v q ∧
      P.pow e K * P.pow x ((-1*r)*s) * P.pow u s * (P.pow v s)⁻¹ = P.pow e q ∧
      P.pow e q * (P.pow x (r*q) * P.pow v q) = P.pow u q := by
  obtain ⟨j, rfl⟩ := hq
  obtain ⟨k, rfl⟩ := hK
  dsimp only
  have a := PowerEquals.self hx
  have ax := a.ne_zero L
  have an := (a.zpow L (-1)).congr (b := -1*r) (by push_cast; ring)
  have aq := (a.zpow L j).congr (b := r * (j : 𝕜)) (by ring)
  have hs : (j : 𝕜) + -1 * (k : 𝕜) = ((j-k : ℤ) : 𝕜) := by push_cast; ring
  rw [hs]
  have as' := (an.zpow L (j-k)).congr (b := (-1*r) * ((j-k : ℤ) : 𝕜)) (by ring)
  have eu : d + e * P.pow x r = e * P.pow x r * (1 + d * P.pow x (-1*r) * e⁻¹) := by
    rw [an.2, zpow_neg_one]
    field_simp
    ring
  have un := L.pow.ne_zero _ _ hu
  have vn : 1 + d * P.pow x (-1*r) * e⁻¹ ≠ 0 := right_ne_zero_of_mul (eu ▸ un)
  refine ⟨L.pow.int_defined _ _ he, an.1, aq.1, as'.1, L.pow.int_defined _ _ un,
    L.pow.int_defined _ _ vn, L.pow.int_defined _ _ vn, ?_, ?_⟩
  · generalize hv : 1 + d * P.pow x (-1*r) * e⁻¹ = v at eu vn ⊢
    rw [as'.2, zpow_neg_one, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int,
      eu, mul_zpow, mul_zpow, inv_zpow]
    have hx' := zpow_ne_zero (j-k) ax
    have hv' := zpow_ne_zero (j-k) vn
    calc
      _ = e ^ k * e ^ (j-k) := by field_simp
      _ = e ^ j := by rw [← zpow_add₀ he]; congr 1; omega
  · generalize hv : 1 + d * P.pow x (-1*r) * e⁻¹ = v at eu ⊢
    rw [aq.2, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, eu, mul_zpow, mul_zpow, mul_assoc]

end OSR.Toolkit
