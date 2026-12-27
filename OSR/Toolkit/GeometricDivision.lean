module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Synthetic division of an integer monomial by a binomial -/

namespace OSR.Toolkit

open Finset

/-- The polynomial dividing `yⁿ − rⁿ` by `y − r`, with no division at `y = r`. -/
def geometricQuotient {K : Type*} [Semiring K] (y r : K) (n : ℕ) : K :=
  ∑ i ∈ range n, y ^ i * r ^ (n - 1 - i)

/-- The Laurent-polynomial version; the negative case uses the same finite sum. -/
noncomputable def signedGeometricQuotient {K : Type*} [Field K] (y r : K) : ℤ → K
  | .ofNat n => geometricQuotient y r n
  | .negSucc n => -(geometricQuotient y r (n + 1)) / (y * r) ^ (n + 1)

/-- Multiplying by the linear divisor recovers the difference of the signed powers. -/
theorem signedGeometricQuotient_mul {K : Type*} [Field K] (y r : K) (n : ℤ)
    (h : n < 0 → y ≠ 0 ∧ r ≠ 0) :
    signedGeometricQuotient y r n * (y - r) = y ^ n - r ^ n := by
  cases n with
  | ofNat n => simpa [signedGeometricQuotient, geometricQuotient, Int.ofNat_eq_natCast] using
      (Commute.all y r).geom_sum₂_mul n
  | negSucc n =>
    obtain ⟨hy, hr⟩ := h (Int.negSucc_lt_zero n)
    simp only [signedGeometricQuotient, Int.negSucc_eq, zpow_neg, ← Int.natCast_succ, zpow_natCast, mul_pow]
    rw [div_mul_eq_mul_div, neg_mul, show geometricQuotient y r (n + 1) * (y - r) =
      y ^ (n + 1) - r ^ (n + 1) from (Commute.all y r).geom_sum₂_mul _]
    field_simp [hy, hr]
    ring

/-- Polynomial or Laurent-polynomial division by `a + by`, followed by a single remainder term. -/
theorem signed_geometric_division {K : Type*} [Field K] {a b y : K} (n : ℤ) (hb : b ≠ 0)
    (hq : a + b * y ≠ 0) (h : n < 0 → y ≠ 0 ∧ a ≠ 0) :
    let r := -a / b
    signedGeometricQuotient y r n / b + r ^ n / (a + b * y) = y ^ n / (a + b * y) := by
  intro r
  have hr := signedGeometricQuotient_mul y r n fun hn => ⟨(h hn).1, div_ne_zero (neg_ne_zero.mpr (h hn).2) hb⟩
  have hmul : a + b * y = b * (y - r) := by dsimp [r]; field_simp; ring
  apply (eq_div_iff hq).2
  rw [add_mul, div_mul_cancel₀ _ hq]
  have he : signedGeometricQuotient y r n / b * (a + b * y) = y ^ n - r ^ n := by
    rw [hmul, ← mul_assoc, div_mul_cancel₀ _ hb, hr]
  rw [he, sub_add_cancel]

/-- Separate the parity (or the residue modulo any positive degree) before dividing. -/
theorem zpow_split_degree {K : Type*} [Field K] (x : K) (m : ℤ) (d : ℕ) :
    x ^ (m % d) * (x ^ d) ^ (m / d) = x ^ m := by
  have he : m % (d : ℤ) + d * (m / d) = m := Int.emod_add_mul_ediv m d
  rw [← zpow_natCast x, ← zpow_mul, ← zpow_add', he]
  by_cases hm : m = 0
  · simp [hm]
  · exact Or.inr (Or.inl (he.symm ▸ hm))

/-- The Laurent polynomial in the quotient, leaving the final pole untouched. -/
noncomputable def monomialBinomialQuotient {K : Type*} [Field K] (x a b : K) (m : ℤ) (d : ℕ) : K :=
  x ^ (m % d) * (signedGeometricQuotient (x ^ d) (-a / b) (m / d) / b)

/-- The monomial numerator of the proper fraction left after division. -/
noncomputable def monomialBinomialRemainder {K : Type*} [Field K] (x a b : K) (m : ℤ) (d : ℕ) : K :=
  x ^ (m % d) * (-a / b) ^ (m / d)

/-- Divide the quotient of signed powers in `xᵈ`, retaining the factor `x^(m % d)`. -/
theorem monomial_binomial_division {K : Type*} [Field K] {x a b : K} (m : ℤ) (d : ℕ)
    (hb : b ≠ 0) (hq : a + b * x ^ d ≠ 0) (h : m < 0 → x ≠ 0 ∧ a ≠ 0) :
    monomialBinomialQuotient x a b m d + monomialBinomialRemainder x a b m d / (a + b * x ^ d) =
      x ^ m / (a + b * x ^ d) := by
  have hs := signed_geometric_division (m / (d : ℤ)) hb hq (fun hn => by
    have hm : m < 0 := lt_of_not_ge fun hm => hn.not_ge (Int.ediv_nonneg hm (Int.natCast_nonneg d))
    exact ⟨pow_ne_zero _ (h hm).1, (h hm).2⟩)
  simp only [monomialBinomialQuotient, monomialBinomialRemainder, mul_div_assoc, ← mul_add]
  rw [hs, ← mul_div_assoc, zpow_split_degree]

end OSR.Toolkit
