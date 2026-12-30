module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.TypeStar

@[expose] public section

/-! # Closed two-denominator split

Expand `(A L / D + B M / D)^(r+s-1) = 1` before introducing any residual integrals.
Each term of the binomial expansion cancels at least one whole denominator.
-/

namespace OSR.RubiExtension

open Finset

variable {K : Type*} [Field K]

/-- There are exactly `r+s` indexed residuals (before dropping zeros or combining terms).
The first sum has only the `A` pole, and the second only the `B` pole.
Only `A`, `B` and `D` must be nonzero; in particular `L` and `M` may vanish. -/
theorem split_two_denominators (A B L M D : K) (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0)
    (h : A * L + B * M = D) :
    let n := r + s - 1
    A ^ (-(r : ℤ)) * B ^ (-(s : ℤ)) =
      (∑ i ∈ range r, (n.choose i : K) * (L / D) ^ i * (M / D) ^ (n-i) *
        A ^ ((i : ℤ) - r) * B ^ (n-i-s)) +
      ∑ i ∈ Ico r (r+s), (n.choose i : K) * (L / D) ^ i * (M / D) ^ (n-i) *
        A ^ (i-r) * B ^ ((n : ℤ) - i - s) := by
  intro n
  have e : A * (L / D) + B * (M / D) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, h, div_self hd]
  have binom : ∑ i ∈ range (r+s), (A * (L / D)) ^ i * (B * (M / D)) ^ (n-i) *
      (n.choose i : K) = 1 := by
    have hn : r + s = n + 1 := by dsimp [n]; omega
    rw [hn, ← add_pow, e, one_pow]
  conv_lhs => rw [← mul_one (A ^ (-(r : ℤ)) * B ^ (-(s : ℤ))), ← binom]
  rw [← sum_range_add_sum_Ico _ (show r ≤ r+s by omega), mul_add, mul_sum, mul_sum]
  have term (i : ℕ) :
      A ^ (-(r : ℤ)) * B ^ (-(s : ℤ)) *
          ((A * (L / D)) ^ i * (B * (M / D)) ^ (n-i) * (n.choose i : K)) =
        (n.choose i : K) * (L / D) ^ i * (M / D) ^ (n-i) *
          A ^ ((i : ℤ) - r) * B ^ (((n-i : ℕ) : ℤ) - s) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ ha, zpow_add₀ hb,
      zpow_natCast, zpow_natCast, mul_pow, mul_pow]
    ring
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    have eB : ((n-i-s : ℕ) : ℤ) = ((n-i : ℕ) : ℤ) - s := by dsimp [n]; omega
    rw [term, ← eB, zpow_natCast]
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hi'⟩ := mem_Ico.mp hi
    have eA : ((i-r : ℕ) : ℤ) = (i : ℤ) - r := by omega
    have eB : ((n-i : ℕ) : ℤ) = (n : ℤ) - i := by dsimp [n]; omega
    rw [term, ← eA, eB, zpow_natCast]

/-- One sum with the same `r+s` terms. If `i < r` then `n-i-s ≥ 0`;
otherwise `i-r ≥ 0`. Neither half introduces a new pole. -/
theorem split_two_denominators_sum (A B L M D : K) (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) (ha : A ≠ 0) (hb : B ≠ 0) (hd : D ≠ 0)
    (h : A * L + B * M = D) :
    let n := r + s - 1
    A ^ (-(r : ℤ)) * B ^ (-(s : ℤ)) =
      ∑ i ∈ range (n+1), (n.choose i : K) * (L/D) ^ (i : ℤ) * (M/D) ^ ((n : ℤ)-i) *
        A ^ ((i : ℤ)-r) * B ^ ((n : ℤ)-i-s) := by
  intro n
  have hn : n+1 = r+s := by dsimp [n]; omega
  rw [hn, ← sum_range_add_sum_Ico _ (show r ≤ r+s by omega)]
  refine (split_two_denominators A B L M D r s hr hs ha hb hd h).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    have e₁ : ((n-i : ℕ) : ℤ) = (n : ℤ)-i := by dsimp [n]; omega
    have e₂ : ((n-i-s : ℕ) : ℤ) = ((n-i : ℕ) : ℤ)-s := by dsimp [n]; omega
    rw [← e₁, ← e₂, zpow_natCast, zpow_natCast, zpow_natCast]
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hi'⟩ := mem_Ico.mp hi
    have e₁ : ((n-i : ℕ) : ℤ) = (n : ℤ)-i := by dsimp [n]; omega
    have e₂ : ((i-r : ℕ) : ℤ) = (i : ℤ)-r := by omega
    rw [← e₁, ← e₂, zpow_natCast, zpow_natCast, zpow_natCast]

end OSR.RubiExtension
