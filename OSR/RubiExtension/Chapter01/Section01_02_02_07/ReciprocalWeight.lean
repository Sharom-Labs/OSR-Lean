module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SignedWeight
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! # Exact rational weight in the reciprocal coordinate

Homogenize the polynomial weight at the same time as the trinomial.
There are no denominator factors from the polynomial weight itself.
These identities use integer powers only and make no branch choices.
-/
namespace OSR.RubiExtension.QuarticQuotients

open Polynomial
open scoped BigOperators

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

noncomputable section

/-- A polynomial of degree at most `n`, with its coefficients in increasing order. -/
def coefficientsPolynomial {n : ℕ} (p : Fin (n + 1) → K) : Polynomial K :=
  ∑ i, C (p i) * X ^ i.val

/-- The numerator of the same polynomial after `t = A / B`. -/
def homogeneousWeight {n : ℕ} (p : Fin (n + 1) → K) (A B : K) : K :=
  ∑ i, p i * A ^ i.val * B ^ (n - i.val)

omit [CharZero K] in
lemma evaluate_homogeneousWeight {n : ℕ} (p : Fin (n + 1) → K) (A : K) {B : K} (hB : B ≠ 0) :
    (coefficientsPolynomial p).eval (A / B) = homogeneousWeight p A B / B ^ n := by
  unfold coefficientsPolynomial homogeneousWeight
  rw [eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, div_pow]
  have h : n = i.val + (n - i.val) := by have := i.isLt; omega
  have hp : B ^ n = B ^ (i.val + (n - i.val)) := congrArg (B ^ ·) h
  have hp' : B ^ n = B ^ i.val * B ^ (n - i.val) := hp.trans (pow_add _ _ _)
  rw [hp']
  field_simp

/-- The numerator of the trinomial at `t = A / B`. -/
def homogeneousQuadratic (a b c A B : K) : K := a * B ^ 2 + b * B * A + c * A ^ 2

omit [CharZero K] in
lemma evaluate_homogeneousQuadratic (a b c A : K) {B : K} (hB : B ≠ 0) :
    quadratic a b c (A / B) = homogeneousQuadratic a b c A B / B ^ 2 := by
  unfold quadratic homogeneousQuadratic
  field_simp

/-- The exact rational multiplier of `du/Y`. In addition to powers of the
old branch factors `A` and `Q`, only powers of `u` can be denominators. -/
theorem reciprocal_weight {n : ℕ} (p : Fin (n + 1) → K) (m j k : ℤ)
    {a b c d e u : K} (he : e ≠ 0) (hu : u ≠ 0) :
    let A := 1 - d * u
    let B := e * u
    let T := A / B
    let Q := homogeneousQuadratic a b c A B;
    -(weight m (coefficientsPolynomial p).eval T * (linear d e T) ^ j *
      (quadratic a b c T) ^ k) / (2 * e) =
      -(A ^ m * homogeneousWeight p A B * Q ^ k) /
        (2 * e * B ^ (m + (n : ℤ) + 2 * k) * u ^ j) := by
  dsimp only
  let A := 1 - d * u
  let B := e * u
  change -(weight m (coefficientsPolynomial p).eval (A / B) * (linear d e (A / B)) ^ j *
    (quadratic a b c (A / B)) ^ k) / (2 * e) =
    -(A ^ m * homogeneousWeight p A B * (homogeneousQuadratic a b c A B) ^ k) /
      (2 * e * B ^ (m + (n : ℤ) + 2 * k) * u ^ j)
  have hB : B ≠ 0 := mul_ne_zero he hu
  have hD : linear d e (A / B) = u⁻¹ := by
    unfold linear A B
    field_simp
    ring
  rw [weight, hD, evaluate_homogeneousWeight p A hB, evaluate_homogeneousQuadratic a b c A hB,
    div_zpow, div_zpow, inv_zpow, zpow_add₀ hB, zpow_add₀ hB,
    zpow_natCast, zpow_mul, zpow_ofNat]
  ring


/-- The chapter's reciprocal cubic expressed as branch-polynomial factors.
The factor `u` in the rational weight is not a root when `c ≠ 0`. -/
theorem reciprocal_branch_factors (a b c d e u : K) :
    cubic a b c d e u =
      (1 - d * u) * homogeneousQuadratic a b c (1 - d * u) (e * u) / e ^ 3 := by
  unfold cubic homogeneousQuadratic
  ring

/-- Old infinity is an ordinary point of the cubic for a genuine quartic. -/
theorem old_infinity_not_branch {a b c d e : K} (hc : c ≠ 0) (he : e ≠ 0) :
    cubic a b c d e 0 ≠ 0 := by
  rw [reciprocal_branch_factors]
  simpa only [mul_zero, sub_zero, homogeneousQuadratic, zero_pow (by decide : 2 ≠ 0),
    zero_mul, add_zero, zero_add, one_pow, mul_one, one_mul] using div_ne_zero hc (pow_ne_zero 3 he)


/-- The polynomial supplied to the rational-weight reducer. As a polynomial
it can also represent degeneracies, which callers must dispatch separately. -/
def reciprocalCurve (a b c d e : K) : Polynomial K :=
  C (e ^ 3)⁻¹ * (1 - C d * X) *
    (C a * (C e * X) ^ 2 + C b * (C e * X) * (1 - C d * X) + C c * (1 - C d * X) ^ 2)

theorem evaluate_reciprocalCurve (a b c d e u : K) :
    (reciprocalCurve a b c d e).eval u = cubic a b c d e u := by
  rw [reciprocal_branch_factors]
  simp only [reciprocalCurve, eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_add, eval_pow,
    homogeneousQuadratic, div_eq_mul_inv]
  ring

/-- Identify the exact normalized weight at the source point, using the
signed branch sheet of `SignedWeight` independently. -/
theorem reciprocal_weight_at_source {n : ℕ} (p : Fin (n + 1) → K) (m j k : ℤ)
    {a b c d e x : K} (he : e ≠ 0) (hD : linear d e (x ^ 2) ≠ 0) :
    let u := (linear d e (x ^ 2))⁻¹
    let A := 1 - d * u
    let B := e * u
    let Q := homogeneousQuadratic a b c A B;
    -(weight m (coefficientsPolynomial p).eval (x ^ 2) * (linear d e (x ^ 2)) ^ j *
      (quadratic a b c (x ^ 2)) ^ k) / (2 * e) =
    -(A ^ m * homogeneousWeight p A B * Q ^ k) /
      (2 * e * B ^ (m + (n : ℤ) + 2 * k) * u ^ j) := by
  simpa only [inverse_linear he hD] using
    (reciprocal_weight p m j k (a := a) (b := b) (c := c) (d := d) he (inv_ne_zero hD))

end
end OSR.RubiExtension.QuarticQuotients
