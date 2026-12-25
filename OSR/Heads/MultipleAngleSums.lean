module

public import OSR.Heads.Binomial
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Powers of cosines as sums of cosines of multiple angles

* `osr1#multiple_angle_sum[a, b, z, p]` is the sum over `j` from `0` to `p` and `k` from `0` to `j`
  of `binomial(p, j) binomial(j, k) a^(p - j) b^j 2^(-j) cos((j - 2 k) z)`.  Its value is
  `(a + b cos z)^p`.  It has a value when `p` is a natural number, 0 included.
* `osr1#multiple_angle_product_sum[y, m, z, n]` is the sum over `j` from `0` to `m` and `k` from `0`
  to `n` of `binomial(m, j) binomial(n, k) 2^(-m - n) cos((m - 2 j) y + (n - 2 k) z)`.  Its value is
  `cos(y)^m cos(z)^n`.  It has a value when `m` and `n` are natural numbers, 0 included.

The powers of `a` and `b` have natural numbers as exponents, and a power with the exponent 0 is 1,
also for `a = 0` or `b = 0`.  So the first sum for `a = 0` and `b = 1` is the one for `cos(z)^p`.
Sines are cosines of a shifted angle: `sin z = cos(z - π/2)`.

RUBI's `ExpandTrigReduce` writes powers of sines and cosines as such sums; the sums here are ours.
The bodies of `arith1#sum` are read with integer exponents only.  The arguments of these heads are
read with every exponent, so the angle may be `c + d x^n` for any `n`.

`multiple_angle_sum_value_natCast` and `multiple_angle_product_sum_value_natCast` are the two values.  They
follow from `cos(u + v) + cos(u - v) = 2 cos u cos v` and `cos 0 = 1` (`IsCosine`).
-/

namespace OSR.Heads

open Finset

variable {α : Type} [Field α] [CharZero α]

/-- What the sums need to know of the cosine. -/
structure IsCosine (cos : α → α) : Prop where
  zero : cos 0 = 1
  add_sub : ∀ u v, cos (u + v) + cos (u - v) = 2 * cos u * cos v

theorem is_cosine_real : IsCosine Real.cos :=
  ⟨Real.cos_zero, fun u v => by rw [Real.cos_add, Real.cos_sub]; ring⟩

theorem is_cosine_complex : IsCosine Complex.cos :=
  ⟨Complex.cos_zero, fun u v => by rw [Complex.cos_add, Complex.cos_sub]; ring⟩

/-- `Σₖ binomial(n, k) cos(w + (n - 2 k) z) = 2^n cos(z)^n cos(w)`, with `k` from 0 to `n`. -/
theorem IsCosine.sum_choose_mul_cos {cos : α → α} (h : IsCosine cos) (z : α) (n : ℕ) :
    ∀ w : α, ∑ k ∈ range (n + 1), (n.choose k : α) * cos (w + ((n : α) - 2 * k) * z) =
      2 ^ n * cos z ^ n * cos w := by
  induction n with
  | zero => intro w; simp
  | succ n ih =>
    intro w
    have h₁ := sum_choose_succ_mul
      (fun k _ => cos (w + (((n + 1 : ℕ) : α) - 2 * (k : α)) * z)) n
    have h₂ : ∀ k : ℕ, w + (((n + 1 : ℕ) : α) - 2 * (k : α)) * z =
        w + z + ((n : α) - 2 * k) * z := fun k => by push_cast; ring
    have h₃ : ∀ k : ℕ, w + (((n + 1 : ℕ) : α) - 2 * ((k + 1 : ℕ) : α)) * z =
        w - z + ((n : α) - 2 * k) * z := fun k => by push_cast; ring
    refine h₁.trans ((congrArg₂ (· + ·)
      (Finset.sum_congr rfl (fun k _ => congrArg (fun t => (n.choose k : α) * cos t) (h₂ k)))
      (Finset.sum_congr rfl (fun k _ => congrArg (fun t => (n.choose k : α) * cos t) (h₃ k)))).trans ?_)
    rw [ih (w + z), ih (w - z), ← mul_add, h.add_sub]
    ring

/-- `Σⱼ Σₖ binomial(p, j) binomial(j, k) a^(p - j) b^j 2^(-j) cos((j - 2 k) z)`, with `j` from 0 to
the natural number `p` and `k` from 0 to `j`. -/
noncomputable def multipleAngleSumValue (cos : α → α) (a b z p : α) : α :=
  ∑ j ∈ range (natValue p + 1), ∑ k ∈ range (j + 1),
    ((natValue p).choose j : α) * (j.choose k : α) * a ^ (natValue p - j) * b ^ j * (2 ^ j)⁻¹ *
      cos (((j : α) - 2 * k) * z)

/-- `Σⱼ Σₖ binomial(m, j) binomial(n, k) 2^(-m - n) cos((m - 2 j) y + (n - 2 k) z)`, with `j` from 0
to the natural number `m` and `k` from 0 to the natural number `n`. -/
noncomputable def multipleAngleProductSumValue (cos : α → α) (y m z n : α) : α :=
  ∑ j ∈ range (natValue m + 1), ∑ k ∈ range (natValue n + 1),
    ((natValue m).choose j : α) * ((natValue n).choose k : α) * (2 ^ (natValue m + natValue n))⁻¹ *
      cos (((natValue m : α) - 2 * j) * y + ((natValue n : α) - 2 * k) * z)

/-- **The value of `osr1#multiple_angle_sum[a, b, z, p]` is `(a + b cos z)^p`.** -/
theorem multiple_angle_sum_value_natCast {cos : α → α} (h : IsCosine cos) (a b z : α) (N : ℕ) :
    multipleAngleSumValue cos a b z (N : α) = (a + b * cos z) ^ N := by
  have h₀ : (2 : α) ≠ 0 := two_ne_zero
  rw [multipleAngleSumValue, natValue_cast, add_comm a, add_pow]
  refine sum_congr rfl fun j _ => ?_
  have h₁ := h.sum_choose_mul_cos z j 0
  simp only [zero_add, h.zero, mul_one] at h₁
  have h₂ : (2 : α) ^ j ≠ 0 := pow_ne_zero _ h₀
  calc _ = (N.choose j : α) * a ^ (N - j) * b ^ j * (2 ^ j)⁻¹ *
        ∑ k ∈ range (j + 1), (j.choose k : α) * cos (((j : α) - 2 * k) * z) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
    _ = _ := by
        rw [h₁, mul_pow]
        field_simp

/-- **The value of `osr1#multiple_angle_product_sum[y, m, z, n]` is `cos(y)^m cos(z)^n`.** -/
theorem multiple_angle_product_sum_value_natCast {cos : α → α} (h : IsCosine cos) (y z : α)
    (M N : ℕ) : multipleAngleProductSumValue cos y (M : α) z (N : α) = cos y ^ M * cos z ^ N := by
  have h₀ : (2 : α) ≠ 0 := two_ne_zero
  have h₁ := h.sum_choose_mul_cos y M 0
  simp only [zero_add, h.zero, mul_one] at h₁
  have h₂ : (2 : α) ^ M ≠ 0 := pow_ne_zero _ h₀
  have h₃ : (2 : α) ^ N ≠ 0 := pow_ne_zero _ h₀
  rw [multipleAngleProductSumValue, natValue_cast, natValue_cast]
  calc _ = (2 ^ (M + N))⁻¹ * (2 ^ N * cos z ^ N) *
        ∑ j ∈ range (M + 1), (M.choose j : α) * cos (((M : α) - 2 * j) * y) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have h₄ := h.sum_choose_mul_cos z N (((M : α) - 2 * j) * y)
        calc _ = (2 ^ (M + N))⁻¹ * (M.choose j : α) * ∑ k ∈ range (N + 1),
              (N.choose k : α) * cos (((M : α) - 2 * j) * y + ((N : α) - 2 * k) * z) := by
              rw [mul_sum]
              exact sum_congr rfl fun k _ => by ring
          _ = _ := by rw [h₄]; ring
    _ = _ := by
        rw [h₁, pow_add]
        field_simp

noncomputable def multipleAngleSumMeaning (cos : α → α) : HeadMeaning α :=
  .point (fun xs => match xs with
      | [a, b, z, p] => multipleAngleSumValue cos a b z p
      | _ => 0)
    (fun xs => match xs with
      | [_, _, _, p] => ∃ m : ℕ, (m : α) = p
      | _ => False)

noncomputable def multipleAngleSum : HeadSemantics :=
  { sym := ⟨"osr1", "multiple_angle_sum"⟩, real := some (multipleAngleSumMeaning Real.cos),
    complex := some (multipleAngleSumMeaning Complex.cos) }

noncomputable def multipleAngleProductSumMeaning (cos : α → α) : HeadMeaning α :=
  .point (fun xs => match xs with
      | [y, m, z, n] => multipleAngleProductSumValue cos y m z n
      | _ => 0)
    (fun xs => match xs with
      | [_, m, _, n] => (∃ k : ℕ, (k : α) = m) ∧ ∃ k : ℕ, (k : α) = n
      | _ => False)

noncomputable def multipleAngleProductSum : HeadSemantics :=
  { sym := ⟨"osr1", "multiple_angle_product_sum"⟩,
    real := some (multipleAngleProductSumMeaning Real.cos),
    complex := some (multipleAngleProductSumMeaning Complex.cos) }

end OSR.Heads
