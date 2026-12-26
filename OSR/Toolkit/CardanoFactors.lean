module

public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.TypeStar
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LinearCombinationRoots

/-!
# Cardano's factors of a cubic without a quadratic term

For `u ≠ 0` with `u ^ 3 = z` and `z ^ 2 + 18 a d ^ 2 z = 12 b ^ 3 d ^ 3`, a linear and a quadratic polynomial have the product `d ^ 2 (a + b x + d x ^ 3)`:

* `cardano_factorization`: the product, with the coefficients as RUBI prints them;
* `cardano_quadratic_nonneg`: over ℝ the quadratic factor is a sum of squares;
* `cube_roots_of_numerals`: the cube roots of 2, 3, 12 and 18 in those coefficients;
* `hasDerivAt_power_ratio_of_product`: the power of a product over the powers of its two factors has the derivative 0.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

/-- The parts of Cardano's formula with `u ^ 3 = z` and `z ^ 2 + 18 a d ^ 2 z = 12 b ^ 3 d ^ 3`, printed with the
cube roots of 2, 3, 12 and 18: the quadratic factor in terms of the two terms `α` and `β` of the linear one. -/
theorem cardano_quadratic_eq {K : Type*} [Field K] [CharZero K] {b d u c₂ c₃ c₁₂ c₁₈ : K} (h₂ : c₂ ^ 3 = 2) (h₃ : c₃ ^ 3 = 3)
    (h₁₂ : c₁₂ = c₂ ^ 2 * c₃) (h₁₈ : c₁₈ = c₂ * c₃ ^ 2) (hu : u ≠ 0) (x : K) :
    b * d * 3⁻¹ + c₁₂ * b ^ 2 * d ^ 2 * (3 * u ^ 2)⁻¹ + u ^ 2 * (3 * c₁₂)⁻¹ +
        -1 * d * (c₂ * b * d * (c₃ * u)⁻¹ + -1 * u * c₁₈⁻¹) * x + d ^ 2 * x ^ 2 =
      (d * x) ^ 2 + -1 * (c₁₈ * b * d * (3 * u)⁻¹ + -1 * u * c₁₈⁻¹) * (d * x) +
        ((c₁₈ * b * d * (3 * u)⁻¹) ^ 2 + (c₁₈ * b * d * (3 * u)⁻¹) * (u * c₁₈⁻¹) + (u * c₁₈⁻¹) ^ 2) := by
  have c2 : c₂ ≠ 0 := by rintro rfl; norm_num at h₂
  have c3 : c₃ ≠ 0 := by rintro rfl; norm_num at h₃
  subst h₁₂ h₁₈
  have e1 : c₂ * b * d * (c₃ * u)⁻¹ = c₂ * c₃ ^ 2 * b * d * (3 * u)⁻¹ := by
    field_simp; linear_combination (-(b * d)) * h₃
  have e2 : c₂ ^ 2 * c₃ * b ^ 2 * d ^ 2 * (3 * u ^ 2)⁻¹ = (c₂ * c₃ ^ 2 * b * d * (3 * u)⁻¹) ^ 2 := by
    field_simp; linear_combination (-(b ^ 2 * d ^ 2)) * h₃
  have e3 : u ^ 2 * (3 * (c₂ ^ 2 * c₃))⁻¹ = (u * (c₂ * c₃ ^ 2)⁻¹) ^ 2 := by
    field_simp; linear_combination h₃
  have e4 : b * d * 3⁻¹ = c₂ * c₃ ^ 2 * b * d * (3 * u)⁻¹ * (u * (c₂ * c₃ ^ 2)⁻¹) := by
    field_simp
  rw [e1, e2, e3]
  linear_combination e4

/-- Cardano's formula: the linear and the quadratic factor give `d ^ 2` times the cubic, for every cube root `u ≠ 0`
of a zero `z` of the resolvent `z ^ 2 + 18 a d ^ 2 z - 12 b ^ 3 d ^ 3`. -/
theorem cardano_factorization {K : Type*} [Field K] [CharZero K] {a b d u c₂ c₃ c₁₂ c₁₈ : K} (h₂ : c₂ ^ 3 = 2) (h₃ : c₃ ^ 3 = 3)
    (h₁₂ : c₁₂ = c₂ ^ 2 * c₃) (h₁₈ : c₁₈ = c₂ * c₃ ^ 2) (hu : u ≠ 0)
    (hz : (u ^ 3) ^ 2 + 18 * a * d ^ 2 * u ^ 3 = 12 * b ^ 3 * d ^ 3) (x : K) :
    (c₁₈ * b * d * (3 * u)⁻¹ + -1 * u * c₁₈⁻¹ + d * x) *
        (b * d * 3⁻¹ + c₁₂ * b ^ 2 * d ^ 2 * (3 * u ^ 2)⁻¹ + u ^ 2 * (3 * c₁₂)⁻¹ +
          -1 * d * (c₂ * b * d * (c₃ * u)⁻¹ + -1 * u * c₁₈⁻¹) * x + d ^ 2 * x ^ 2) =
      d ^ 2 * (a + b * x + d * x ^ 3) := by
  rw [cardano_quadratic_eq h₂ h₃ h₁₂ h₁₈ hu]
  have c2 : c₂ ≠ 0 := by rintro rfl; norm_num at h₂
  have c3 : c₃ ≠ 0 := by rintro rfl; norm_num at h₃
  have c18 : c₁₈ ≠ 0 := h₁₈ ▸ mul_ne_zero c2 (pow_ne_zero 2 c3)
  have hc : c₁₈ ^ 3 = 18 := by
    rw [h₁₈]; linear_combination (c₃ ^ 6) * h₂ + 2 * (c₃ ^ 3 + 3) * h₃
  have e1 : c₁₈ * b * d * (3 * u)⁻¹ * (u * c₁₈⁻¹) = b * d * 3⁻¹ := by field_simp
  have e2 : (c₁₈ * b * d * (3 * u)⁻¹) ^ 3 - (u * c₁₈⁻¹) ^ 3 = a * d ^ 2 := by
    rw [mul_pow u, inv_pow, hc, mul_pow, mul_pow, mul_pow, hc]
    field_simp
    linear_combination (-27 : K) * hz
  generalize c₁₈ * b * d * (3 * u)⁻¹ = α at *
  rw [show -1 * u * c₁₈⁻¹ = -1 * (u * c₁₈⁻¹) by ring]
  generalize u * c₁₈⁻¹ = β at *
  linear_combination e2 + 3 * d * x * e1

/-- Over ℝ the quadratic factor of Cardano's formula is a sum of squares. -/
theorem cardano_quadratic_nonneg {b d u c₂ c₃ c₁₂ c₁₈ : ℝ} (h₂ : c₂ ^ 3 = 2) (h₃ : c₃ ^ 3 = 3)
    (h₁₂ : c₁₂ = c₂ ^ 2 * c₃) (h₁₈ : c₁₈ = c₂ * c₃ ^ 2) (hu : u ≠ 0) (x : ℝ) :
    0 ≤ b * d * 3⁻¹ + c₁₂ * b ^ 2 * d ^ 2 * (3 * u ^ 2)⁻¹ + u ^ 2 * (3 * c₁₂)⁻¹ +
          -1 * d * (c₂ * b * d * (c₃ * u)⁻¹ + -1 * u * c₁₈⁻¹) * x + d ^ 2 * x ^ 2 := by
  rw [cardano_quadratic_eq h₂ h₃ h₁₂ h₁₈ hu]
  generalize c₁₈ * b * d * (3 * u)⁻¹ = α
  rw [show -1 * u * c₁₈⁻¹ = -1 * (u * c₁₈⁻¹) by ring]
  generalize u * c₁₈⁻¹ = β
  nlinarith [sq_nonneg (2 * (d * x) - (α - β)), sq_nonneg (α + β)]

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The four cube roots in Cardano's formula. -/
theorem cube_roots_of_numerals (L : InterpretationLaws I P) (hlt : ∀ n : ℕ, 0 < n → I.lt 0 (n : 𝕜)) :
    (∀ n : ℕ, 0 < n → P.powDefined (n : 𝕜) (1 * 3⁻¹)) ∧ P.pow 2 (1 * 3⁻¹) ^ 3 = 2 ∧ P.pow 3 (1 * 3⁻¹) ^ 3 = 3 ∧
      P.pow 12 (1 * 3⁻¹) = P.pow 2 (1 * 3⁻¹) ^ 2 * P.pow 3 (1 * 3⁻¹) ∧ P.pow 18 (1 * 3⁻¹) = P.pow 2 (1 * 3⁻¹) * P.pow 3 (1 * 3⁻¹) ^ 2 := by
  have hd : ∀ n : ℕ, 0 < n → P.powDefined (n : 𝕜) (1 * 3⁻¹) := fun n hn => L.powDefined_of_pos (hlt n hn)
  have hm : ∀ m n : ℕ, 0 < m → 0 < n → P.pow ((m * n : ℕ) : 𝕜) (1 * 3⁻¹) = P.pow (m : 𝕜) (1 * 3⁻¹) * P.pow (n : 𝕜) (1 * 3⁻¹) := fun m n hm hn => by
    rw [Nat.cast_mul]
    exact (L.alg.mul_base (m : 𝕜) (n : 𝕜) (1 * 3⁻¹) (.inr (hlt m hm)) (by simpa using hd (m * n) (Nat.mul_pos hm hn)) (hd n hn)).2
  have h3 : (1 * 3⁻¹ : 𝕜) * (3 : ℕ) = 1 := by push_cast; field_simp
  have r : ∀ n : ℕ, 0 < n → P.pow (n : 𝕜) (1 * 3⁻¹) ^ 3 = n := fun n hn => L.root_power_pow_eq_self (hd n hn) 3 h3
  have m6 := hm 2 3 two_pos three_pos
  have m12 := hm 2 6 two_pos (by norm_num)
  have m18 := hm 3 6 three_pos (by norm_num)
  norm_num at m6 m12 m18
  refine ⟨hd, by simpa using r 2 two_pos, by simpa using r 3 three_pos, ?_, ?_⟩
  · norm_num; rw [m12, m6]; ring
  · norm_num; rw [m18, m6]; ring

/-- The powers of a product and of its factors differ by a locally constant factor. -/
theorem hasDerivAt_power_ratio_of_product (L : InterpretationLaws I P) {f l q : 𝕜 → 𝕜} {c p t : 𝕜} (hc : c ≠ 0) (h : ∀ v, l v * q v = c * f v)
    (hl : DifferentiableAt 𝕜 l t) (hq : DifferentiableAt 𝕜 q t) (df : P.powDefined (f t) p) (dl : P.powDefined (l t) p) (dq : P.powDefined (q t) p) :
    HasDerivAt (fun v => P.pow (f v) p * (P.pow (l v) p * P.pow (q v) p)⁻¹) 0 t := by
  have sl := HasLogarithmicDerivativeAt.of_deriv hl.hasDerivAt (L.pow.ne_zero _ _ dl)
  have sq := HasLogarithmicDerivativeAt.of_deriv hq.hasDerivAt (L.pow.ne_zero _ _ dq)
  have sf := ((HasLogarithmicDerivativeAt.const (inv_ne_zero hc) t).mul (sl.mul sq)).congr (g := f)
    (.of_forall fun v => by rw [h v, inv_mul_cancel_left₀ hc])
  exact ((sf.pow L df).mul ((sl.pow L dl).mul (sq.pow L dq)).inv).hasDerivAt_zero (by ring)

end

end OSR.Toolkit
