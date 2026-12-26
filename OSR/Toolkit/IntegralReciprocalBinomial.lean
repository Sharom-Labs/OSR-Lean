module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-! # Reciprocal binomial factorization at integral order -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

def integralReciprocalBinomialSample (s : String) : ℂ :=
  if s = "d" then -2 else if s = "mn" then -1 else 1

/-- Factoring `c + d*x^(-n)` at integral order `q` needs no slit-plane
conditions: the shifted powers multiply exactly, and the extracted factor is `1`. -/
theorem integral_reciprocal_binomial {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {x n c d q K : 𝕜} (hx : P.powDefined x (-1 * n))
    (hu : P.powDefined (c + d * P.pow x (-1 * n)) q)
    (hq : ∃ j : ℤ, q = j) (hK : ∃ k : ℤ, K = k) :
    let u := c + d * P.pow x (-1 * n)
    let v := d + c * P.pow x n
    let s := q + -1 * K
    P.powDefined x n ∧ P.powDefined x (n*q) ∧ P.powDefined x (n*s) ∧
      P.powDefined u s ∧ P.powDefined v s ∧ P.powDefined v q ∧
      P.pow x (n*s) * P.pow u s * (P.pow v s)⁻¹ = 1 ∧
      P.pow v q * (P.pow x (n*q))⁻¹ = P.pow u q := by
  obtain ⟨j, rfl⟩ := hq
  obtain ⟨k, rfl⟩ := hK
  dsimp only
  have a := ((PowerEquals.self hx).zpow L (-1)).congr (b := n) (by push_cast; ring)
  have ax := (PowerEquals.self a.1).ne_zero L
  have au := L.pow.ne_zero _ _ hu
  have he : d + c * P.pow x n = (c + d * P.pow x (-1 * n)) * P.pow x n := by
    rw [a.2]
    simp only [zpow_neg_one]
    have h := (PowerEquals.self hx).ne_zero L
    rw [add_mul, mul_assoc d, mul_inv_cancel₀ h, mul_one, add_comm]
  have av : d + c * P.pow x n ≠ 0 := by rw [he]; exact mul_ne_zero au ax
  have hq := ((PowerEquals.self a.1).zpow L j).congr (b := n * (j : 𝕜)) (by ring)
  have hs := ((PowerEquals.self a.1).zpow L (j-k)).congr (b := n * ((j : 𝕜) + -1 * (k : 𝕜))) (by push_cast; ring)
  have hs' : (j : 𝕜) + -1 * (k : 𝕜) = ((j-k : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨a.1, hq.1, hs.1, ?_, ?_, L.pow.int_defined _ _ av, ?_, ?_⟩
  · rw [hs']; exact L.pow.int_defined _ _ au
  · rw [hs']; exact L.pow.int_defined _ _ av
  · rw [hs.2, hs', L.pow.pow_int, L.pow.pow_int, he, mul_zpow, mul_comm (P.pow x n ^ (j-k))]
    exact mul_inv_cancel₀ (mul_ne_zero (zpow_ne_zero _ au) (zpow_ne_zero _ ax))
  · rw [hq.2, L.pow.pow_int, L.pow.pow_int, he, mul_zpow, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ax), mul_one]

end OSR.Toolkit
