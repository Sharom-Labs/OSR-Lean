module

public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.PositiveFactor
public import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.LocalSubstitution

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

/-- Clearing a reciprocal binomial at integral outer order splits the scale at the combined
order. The inner order need not be integral: reciprocal powers share their source domain. -/
theorem scaled_reciprocal_binomial {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) (Z : PositiveFactor I P) {v d m n a b : 𝕜} (k : ℤ)
    (hm : P.powDefined (d * v) m) (hn : P.powDefined v⁻¹ n)
    (ha : a + b * P.pow v⁻¹ n ≠ 0) (hs : (∃ j : ℤ, n * k = j) ∨ I.lt 0 d) :
    let q := n * (k : 𝕜)
    v ≠ 0 ∧ P.powDefined d q ∧ P.powDefined (d * v) (m - q) ∧ P.powDefined v n ∧
      b + a * P.pow v n ≠ 0 ∧
      P.pow d q * (P.pow (d * v) (m - q) * (b + a * P.pow v n) ^ k) =
        P.pow (d * v) m * (a + b * P.pow v⁻¹ n) ^ k := by
  dsimp only
  have hw := L.pow.ne_zero _ _ hm
  obtain ⟨d0, v0⟩ := mul_ne_zero_iff.1 hw
  obtain ⟨hn', he⟩ := L.pow_reciprocal J hn
  rw [inv_inv] at hn' he
  obtain ⟨hq, hq'⟩ := L.alg.mul_int v n k hn'
  have hq'' : P.powDefined (d * v) (n * (k : 𝕜)) := by
    rcases hs with ⟨j, e⟩ | hd
    · rw [e]; exact L.pow.int_defined _ _ hw
    · exact J.mul_pos _ _ _ hd hq
  obtain ⟨hd, hscale⟩ := L.alg.mul_base _ _ _ hs hq'' hq
  obtain ⟨he', e'⟩ := L.alg.add _ _ _ hm (L.pow_neg_defined hq'')
  rw [L.pow_neg hq''] at e'
  have hb : a + b * P.pow v⁻¹ n = (b + a * P.pow v n) * P.pow v⁻¹ n := by
    rw [he]
    linear_combination a * (mul_inv_cancel₀ (L.pow_ne hn)).symm
  refine ⟨v0, hd, by simpa [sub_eq_add_neg] using he', hn', left_ne_zero_of_mul (hb ▸ ha), ?_⟩
  rw [sub_eq_add_neg, e', hscale, hq', hb, he, mul_zpow, inv_zpow]
  field_simp [L.pow_ne hd, zpow_ne_zero k (L.pow_ne hn)]


/-- Factor a stationary reciprocal binomial using the written scalar identity.
The extracted constant may use its principal value even on the negative real axis. -/
theorem scaled_reciprocal_binomial_of_written_scale {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {v d m n a b : 𝕜} (k : ℤ)
    (hn : P.powDefined v⁻¹ n) (ha : a + b * P.pow v⁻¹ n ≠ 0)
    (hscale : P.pow d (n*k) * P.pow (d*v) (m-n*k) * P.pow v (n*k) = P.pow (d*v) m) :
    P.powDefined v n ∧ b + a * P.pow v n ≠ 0 ∧
      P.pow d (n*k) * (P.pow (d*v) (m-n*k) * (b + a * P.pow v n)^k) =
        P.pow (d*v) m * (a + b * P.pow v⁻¹ n)^k := by
  obtain ⟨hn', he⟩ := L.pow_reciprocal J hn
  rw [inv_inv] at hn' he
  obtain ⟨_, hq⟩ := L.alg.mul_int v n k hn'
  have hb : a + b * P.pow v⁻¹ n = (b + a * P.pow v n) * P.pow v⁻¹ n := by
    rw [he]
    linear_combination a * (mul_inv_cancel₀ (L.pow_ne hn)).symm
  refine ⟨hn', left_ne_zero_of_mul (hb ▸ ha), ?_⟩
  rw [← hscale, hq, hb, he, mul_zpow, inv_zpow]
  have hw := zpow_ne_zero k (L.pow_ne hn)
  generalize P.pow v⁻¹ n ^ k = w at hw ⊢
  field_simp

end OSR.Toolkit
