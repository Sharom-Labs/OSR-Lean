module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SplitTerminal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-! # Polynomial fractions for the reciprocal weight

Move the negative integer orders into the denominator. This is shared by
real quadratic factors and split linear factors; no fraction is inferred
from a sampled value of the integrand.
-/
namespace OSR.RubiExtension.QuarticQuotients

open Polynomial
open scoped BigOperators

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

noncomputable section

/-- A polynomial numerator for the product of a polynomial and integer
powers of the supplied denominator factors. -/
def fractionNumerator {ι : Type*} (s : Finset ι) (G : ι → Polynomial K)
    (order : ι → ℤ) (H : Polynomial K) : Polynomial K :=
  H * ∏ i ∈ s, G i ^ (order i).toNat

omit [CharZero K] in
lemma evaluate_fractionNumerator {ι : Type*} (s : Finset ι) (G : ι → Polynomial K)
    (order : ι → ℤ) (H : Polynomial K) (u : K) :
    (fractionNumerator s G order H).eval u / (∏ i ∈ s, (G i).eval u ^ (-(order i)).toNat) =
      H.eval u * ∏ i ∈ s, (G i).eval u ^ order i := by
  simp only [fractionNumerator, eval_mul, eval_prod, eval_pow]
  rw [mul_div_assoc, ← Finset.prod_div_distrib]
  apply congrArg (H.eval u * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  cases order i with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc, div_eq_mul_inv]

/-- The homogeneous polynomial of the original weight in the variable `u`. -/
def homogeneousNumerator {n : ℕ} (p : Fin (n+1) → K) (d e : K) : Polynomial K :=
  ∑ i, C (p i) * (1 - C d * X) ^ i.val * (C e * X) ^ (n-i.val)

omit [CharZero K] in
lemma evaluate_homogeneousNumerator {n : ℕ} (p : Fin (n+1) → K) (d e u : K) :
    (homogeneousNumerator p d e).eval u = homogeneousWeight p (1-d*u) (e*u) := by
  simp only [homogeneousNumerator, homogeneousWeight, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_sub, eval_one, eval_X]

/-- After making the two transformed branch factors monic, every
nonbranch order has combined into a single power of `u`. -/
theorem reciprocal_factored_multiplier {n : ℕ} (p : Fin (n + 1) → K) (m j k : ℤ)
    {a b c d e x L Q γ δ : K} (he : e ≠ 0) (hD : linear d e (x ^ 2) ≠ 0)
    (hL : 1-d*reciprocalCoordinate d e x = γ*L)
    (hQ : homogeneousQuadratic a b c (1-d*reciprocalCoordinate d e x) (e*reciprocalCoordinate d e x) = δ*Q) :
    let u := reciprocalCoordinate d e x
    let H := homogeneousNumerator p d e
    let M := m + (n : ℤ) + 2*k
    let h := -(γ^m*δ^k)/(2*e*e^M)
    sourceMultiplier a b c d e (coefficientsPolynomial p).eval m j k x =
      (C h * H).eval u * (L^m*Q^k*u^(-(M+j))) := by
  intro u H M h
  have hu : u ≠ 0 := inv_ne_zero hD
  have hf := reciprocal_weight_at_source p m j k (a := a) (b := b) (c := c) he hD
  change sourceMultiplier a b c d e (coefficientsPolynomial p).eval m j k x =
    -((1-d*u)^m*homogeneousWeight p (1-d*u) (e*u)*homogeneousQuadratic a b c (1-d*u) (e*u)^k) /
      (2*e*(e*u)^M*u^j) at hf
  change 1-d*u = γ*L at hL
  change homogeneousQuadratic a b c (1-d*u) (e*u) = δ*Q at hQ
  rw [hf, hQ, hL, mul_zpow, mul_zpow, mul_zpow, eval_mul, eval_C, evaluate_homogeneousNumerator, hL,
    zpow_neg (n := M+j), zpow_add₀ hu M j]
  unfold h
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end OSR.RubiExtension.QuarticQuotients
