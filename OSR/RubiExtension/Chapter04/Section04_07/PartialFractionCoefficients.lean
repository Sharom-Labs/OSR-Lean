module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Partial fractions of two denominators, coefficients at once

For `S^2 + T^2 - 2*q*S*T = p^2` the quotient `1/(S^r*T^s)` is a sum of `r+s` terms, each with a power
of one denominator and at most one factor of the other coordinate. The coefficients are finite sums
of products of two binomial coefficients in `ρ = q/p`. They satisfy the recurrence that the relation
between `S` and `T` gives for the quotients. -/

namespace OSR.RubiExtension.PartialFractions

open Finset

variable {K : Type} [Field K]

/-- The summand of the coefficient: `Binomial[s+k-1,k]*ρ^k*Binomial[Ceiling[(s+k)/2]+l-1,l]*κ^l`. -/
def coefficientTerm (κ ρ : K) (s k l : ℕ) : K :=
  ((s+k-1).choose k : K) * ρ^k * ((s+k+1)/2+l-1).choose l * κ^l

/-- The coefficient of order `n` at a pole beside a denominator of order `s`. -/
def coefficient (κ ρ : K) (s n : ℕ) : K :=
  ∑ l ∈ range (n/2+1), coefficientTerm κ ρ s (n-2*l) l

private theorem choose_step (s k : ℕ) :
    (s+2+(k+2)-1).choose (k+2) =
      (s+2+k-1).choose k + (s+(k+2)-1).choose (k+2) + 2*(s+1+(k+1)-1).choose (k+1) := by
  rw [show s+2+(k+2)-1 = s+k+1+1+1 by omega, show s+2+k-1 = s+k+1 by omega,
    show s+(k+2)-1 = s+k+1 by omega, show s+1+(k+1)-1 = s+k+1 by omega,
    Nat.choose_succ_succ (s+k+1+1), Nat.choose_succ_succ (s+k+1), Nat.choose_succ_succ (s+k+1)]
  ring

private theorem pascal (h l : ℕ) : (h+1+(l+1)-1).choose (l+1) = (h+1+l-1).choose l + (h+(l+1)-1).choose (l+1) := by
  rw [show h+1+(l+1)-1 = h+l+1 by omega, show h+1+l-1 = h+l by omega, show h+(l+1)-1 = h+l by omega,
    Nat.choose_succ_succ]

private def guarded (κ ρ : K) (s n l : ℕ) : K := if 2*l ≤ n then coefficientTerm κ ρ s (n-2*l) l else 0

private theorem coefficient_eq (κ ρ : K) (s n M : ℕ) (h : n/2+1 ≤ M) :
    coefficient κ ρ s n = ∑ l ∈ range M, guarded κ ρ s n l := by
  rw [coefficient, ← sum_subset (range_mono h) (f := guarded κ ρ s n)]
  · exact sum_congr rfl fun l hl => by rw [guarded, ite_eq_left (by have := mem_range.1 hl; omega)]
  · intro l _ hl
    rw [guarded, ite_eq_right (by rw [mem_range] at hl; omega)]

private theorem guarded_zero (κ ρ : K) (s n : ℕ) :
    guarded κ ρ (s+2) (n+2) 0 = ρ^2*guarded κ ρ (s+2) n 0 + guarded κ ρ s (n+2) 0 +
      2*ρ*guarded κ ρ (s+1) (n+1) 0 := by
  have h := congrArg (Nat.cast (R := K)) (choose_step s n)
  push_cast at h
  simp only [guarded, coefficientTerm, mul_zero, Nat.zero_le, ite_true, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, mul_one, h]
  ring

private theorem guarded_succ (κ ρ : K) (s n l : ℕ) :
    guarded κ ρ (s+2) (n+2) (l+1) = κ*guarded κ ρ (s+2) n l + ρ^2*guarded κ ρ (s+2) n (l+1) +
      guarded κ ρ s (n+2) (l+1) + 2*ρ*guarded κ ρ (s+1) (n+1) (l+1) := by
  by_cases hl : 2*l ≤ n
  swap
  · simp only [guarded]
    rw [ite_eq_right (by omega), ite_eq_right hl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hp (N : ℕ) := congrArg (Nat.cast (R := K)) (pascal ((s+N+1)/2) l)
  push_cast at hp
  simp only [guarded]
  rw [ite_eq_left (show 2*(l+1) ≤ 2*l+k+2 by omega), ite_eq_left hl, show 2*l+k+2-2*(l+1) = k by omega,
    show 2*l+k-2*l = k by omega]
  match k with
  | 0 =>
    rw [ite_eq_right (show ¬2*(l+1) ≤ 2*l+0 by omega), ite_eq_right (show ¬2*(l+1) ≤ 2*l+0+1 by omega),
      ite_eq_left (show 2*(l+1) ≤ 2*l+0+2 by omega)]
    have h := hp 0
    simp only [coefficientTerm, show (s+2+0+1)/2 = (s+0+1)/2+1 by omega, h, Nat.choose_zero_right]
    ring
  | 1 =>
    rw [ite_eq_right (show ¬2*(l+1) ≤ 2*l+1 by omega), ite_eq_left (show 2*(l+1) ≤ 2*l+1+1 by omega),
      ite_eq_left (show 2*(l+1) ≤ 2*l+1+2 by omega), show 2*l+1+1-2*(l+1) = 0 by omega]
    have h := hp 1
    simp only [coefficientTerm, show (s+2+1+1)/2 = (s+1+1)/2+1 by omega, h, Nat.choose_zero_right,
      Nat.choose_one_right, show s+2+1-1 = s+2 by omega, show s+1-1 = s by omega,
      show (s+1+0+1)/2 = (s+1+1)/2 by omega]
    push_cast
    ring
  | k+2 =>
    rw [ite_eq_left (show 2*(l+1) ≤ 2*l+(k+2) by omega), ite_eq_left (show 2*(l+1) ≤ 2*l+(k+2)+1 by omega),
      ite_eq_left (show 2*(l+1) ≤ 2*l+(k+2)+2 by omega), show 2*l+(k+2)-2*(l+1) = k by omega,
      show 2*l+(k+2)+1-2*(l+1) = k+1 by omega]
    have h := hp (k+2)
    have h' := congrArg (Nat.cast (R := K)) (choose_step s k)
    push_cast at h'
    simp only [coefficientTerm, show (s+2+(k+2)+1)/2 = (s+(k+2)+1)/2+1 by omega, h, h',
      show (s+2+k+1)/2 = (s+(k+2)+1)/2 by omega, show (s+1+(k+1)+1)/2 = (s+(k+2)+1)/2 by omega]
    ring

theorem coefficient_zero (κ ρ : K) (s : ℕ) : coefficient κ ρ s 0 = 1 := by
  simp [coefficient, coefficientTerm]

theorem coefficient_one (κ ρ : K) (s : ℕ) : coefficient κ ρ s 1 = s*ρ := by
  simp [coefficient, coefficientTerm]

theorem coefficient_order_zero (κ ρ : K) (n : ℕ) : coefficient κ ρ 0 (n+1) = 0 := by
  refine sum_eq_zero fun l hl => ?_
  have hl' := mem_range.1 hl
  rcases Nat.eq_zero_or_pos (n+1-2*l) with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, l = j+1 := ⟨l-1, by omega⟩
    simp [coefficientTerm, h]
  · obtain ⟨j, hj⟩ : ∃ j, n+1-2*l = j+1 := ⟨_, (Nat.sub_add_cancel h).symm⟩
    simp [coefficientTerm, hj]

theorem coefficient_step (κ ρ : K) (s n : ℕ) :
    coefficient κ ρ (s+2) (n+2) = (ρ^2+κ)*coefficient κ ρ (s+2) n + coefficient κ ρ s (n+2) +
      2*ρ*coefficient κ ρ (s+1) (n+1) := by
  rw [coefficient_eq κ ρ (s+2) (n+2) (n+1+1) (by omega), coefficient_eq κ ρ s (n+2) (n+1+1) (by omega),
    coefficient_eq κ ρ (s+1) (n+1) (n+1+1) (by omega), add_mul]
  nth_rw 1 [coefficient_eq κ ρ (s+2) n (n+1+1) (by omega)]
  rw [coefficient_eq κ ρ (s+2) n (n+1) (by omega)]
  simp only [sum_range_succ' _ (n+1), guarded_succ, guarded_zero, sum_add_distrib, ← mul_sum]
  ring

theorem coefficient_order_one_step (κ ρ : K) (n : ℕ) :
    coefficient κ ρ 1 (n+2) = (ρ^2+κ)*coefficient κ ρ 1 n := by
  have h0 : guarded κ ρ 1 (n+2) 0 = ρ^2*guarded κ ρ 1 n 0 := by
    simp only [guarded, coefficientTerm, mul_zero, Nat.zero_le, ite_true, Nat.sub_zero, Nat.choose_zero_right,
      show 1+(n+2)-1 = n+2 by omega, show 1+n-1 = n by omega, Nat.choose_self]
    ring
  have h1 (l : ℕ) : guarded κ ρ 1 (n+2) (l+1) = κ*guarded κ ρ 1 n l + ρ^2*guarded κ ρ 1 n (l+1) := by
    by_cases hl : 2*l ≤ n
    swap
    · simp only [guarded]
      rw [ite_eq_right (by omega), ite_eq_right hl, ite_eq_right (by omega)]
      ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    have h := congrArg (Nat.cast (R := K)) (pascal (k/2) l)
    push_cast at h
    simp only [guarded]
    rw [ite_eq_left (show 2*(l+1) ≤ 2*l+k+2 by omega), ite_eq_left hl, show 2*l+k+2-2*(l+1) = k by omega,
      show 2*l+k-2*l = k by omega]
    simp only [coefficientTerm, show 1+k-1 = k by omega, Nat.choose_self, show (1+k+1)/2 = k/2+1 by omega, h]
    by_cases hk : 2 ≤ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [ite_eq_left (by omega), show 2*l+(j+2)-2*(l+1) = j by omega]
      simp only [show 1+j-1 = j by omega, Nat.choose_self, show (1+j+1)/2 = (j+2)/2 by omega]
      ring
    · rw [ite_eq_right (by omega), show k/2 = 0 by omega]
      simp only [show 0+(l+1)-1 = l by omega, Nat.choose_succ_self]
      push_cast
      ring
  rw [coefficient_eq κ ρ 1 (n+2) (n+1+1) (by omega), add_mul]
  nth_rw 1 [coefficient_eq κ ρ 1 n (n+1+1) (by omega)]
  rw [coefficient_eq κ ρ 1 n (n+1) (by omega)]
  simp only [sum_range_succ' _ (n+1), h0, h1, sum_add_distrib, ← mul_sum]
  ring

/-- The terms with a pole of the first denominator, `σ = 1/S`, without their power of `p`. -/
def poleSum (κ ρ σ X : K) (r s : ℕ) : K :=
  ∑ n ∈ range r, coefficient κ ρ s n * σ^(r-n) * X^((s+n)%2)

private theorem poleSum_shift (κ ρ σ X : K) (r s : ℕ) (f : ℕ → K)
    (h : ∀ n, coefficient κ ρ (s+2) (n+2) = (ρ^2+κ)*coefficient κ ρ (s+2) n + f n) :
    ∑ n ∈ range r, coefficient κ ρ (s+2) (n+2) * σ^(r-n) * X^((s+2+(n+2))%2) =
      (ρ^2+κ)*poleSum κ ρ σ X r (s+2) + ∑ n ∈ range r, f n * σ^(r-n) * X^((s+n)%2) := by
  rw [poleSum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [h, show (s+2+(n+2))%2 = (s+n)%2 by omega, show (s+2+n)%2 = (s+n)%2 by omega]
  ring

private theorem poleSum_step (κ ρ σ X : K) (r s : ℕ) :
    poleSum κ ρ σ X (r+2) (s+2) = (ρ^2+κ)*poleSum κ ρ σ X r (s+2) + poleSum κ ρ σ X (r+2) s +
      2*ρ*poleSum κ ρ σ X (r+1) (s+1) := by
  have h := poleSum_shift κ ρ σ X r s (fun n => coefficient κ ρ s (n+2)+2*ρ*coefficient κ ρ (s+1) (n+1))
    (fun n => by rw [coefficient_step]; ring)
  have e1 : poleSum κ ρ σ X (r+2) (s+2) =
      (∑ n ∈ range r, coefficient κ ρ (s+2) (n+2) * σ^(r-n) * X^((s+2+(n+2))%2)) +
        ((s : K)+2)*ρ*σ^(r+1)*X^((s+1)%2) + σ^(r+2)*X^(s%2) := by
    rw [poleSum, sum_range_succ', sum_range_succ', coefficient_zero, coefficient_one,
      show (s+2+(0+1))%2 = (s+1)%2 by omega, show (s+2+0)%2 = s%2 by omega]
    simp only [show ∀ n, r+2-(n+1+1) = r-n by omega, show r+2-(0+1) = r+1 by omega]
    push_cast
    ring
  have e2 : poleSum κ ρ σ X (r+2) s =
      (∑ n ∈ range r, coefficient κ ρ s (n+2) * σ^(r-n) * X^((s+n)%2)) +
        (s : K)*ρ*σ^(r+1)*X^((s+1)%2) + σ^(r+2)*X^(s%2) := by
    rw [poleSum, sum_range_succ', sum_range_succ', coefficient_zero, coefficient_one]
    simp only [show ∀ n, r+2-(n+1+1) = r-n by omega, show r+2-(0+1) = r+1 by omega,
      show ∀ n, (s+(n+1+1))%2 = (s+n)%2 by omega, show ∀ n, n+1+1 = n+2 from fun _ => rfl]
    generalize ∑ n ∈ range r, coefficient κ ρ s (n+2) * σ^(r-n) * X^((s+n)%2) = Z
    simp
  have e3 : poleSum κ ρ σ X (r+1) (s+1) =
      (∑ n ∈ range r, coefficient κ ρ (s+1) (n+1) * σ^(r-n) * X^((s+n)%2)) + σ^(r+1)*X^((s+1)%2) := by
    rw [poleSum, sum_range_succ', coefficient_zero]
    simp only [show ∀ n, r+1-(n+1) = r-n by omega, show ∀ n, (s+1+(n+1))%2 = (s+n)%2 by omega]
    simp
  rw [e1, h, e2, e3]
  simp only [add_mul, sum_add_distrib, mul_add, mul_sum]
  have : ∀ n, 2*ρ*coefficient κ ρ (s+1) (n+1) * σ^(r-n) * X^((s+n)%2) =
    2*ρ*(coefficient κ ρ (s+1) (n+1) * σ^(r-n) * X^((s+n)%2)) := fun n => by ring
  simp only [this]
  ring

private theorem poleSum_order_one_step (κ ρ σ X : K) (r : ℕ) :
    poleSum κ ρ σ X (r+2) 1 = (ρ^2+κ)*poleSum κ ρ σ X r 1 + σ^(r+2)*X + ρ*σ^(r+1) := by
  have e : (ρ^2+κ)*poleSum κ ρ σ X r 1 =
      ∑ n ∈ range r, coefficient κ ρ 1 (n+2) * σ^(r-n) * X^((1+n)%2) := by
    rw [poleSum, mul_sum]
    exact sum_congr rfl fun n _ => by rw [coefficient_order_one_step]; ring
  rw [e, poleSum, sum_range_succ', sum_range_succ', coefficient_zero, coefficient_one]
  simp only [show ∀ n, r+2-(n+1+1) = r-n by omega, show r+2-(0+1) = r+1 by omega,
    show ∀ n, (1+(n+1+1))%2 = (1+n)%2 by omega, show ∀ n, n+1+1 = n+2 from fun _ => rfl]
  generalize ∑ n ∈ range r, coefficient κ ρ 1 (n+2) * σ^(r-n) * X^((1+n)%2) = Z
  simp
  ring

private theorem poleSum_order_zero (κ ρ σ X : K) (r : ℕ) : poleSum κ ρ σ X (r+1) 0 = σ^(r+1) := by
  rw [poleSum, sum_range_succ', coefficient_zero, sum_eq_zero fun n _ => by rw [coefficient_order_zero]; ring]
  simp

private theorem poleSum_empty (κ ρ σ X : K) (s : ℕ) : poleSum κ ρ σ X 0 s = 0 := sum_range_zero _

/-- The relations of two denominators `1/σ`, `1/τ` with the coordinates `X`, `Y` and `π = 1/p`. -/
structure Relations (κ q π σ τ X Y : K) : Prop where
  unit : π^2 = (q*π)^2+κ
  both : σ^2*τ^2 = π^2*(σ^2+τ^2-2*q*σ*τ)
  left : σ*τ^2 = π^2*(σ-q*τ)+π*Y*τ^2
  right : σ^2*τ = π^2*(τ-q*σ)-π*X*σ^2
  one : σ*τ = π*(Y*τ-X*σ)

private theorem Relations.symm {κ q π σ τ X Y : K} (h : Relations κ q π σ τ X Y) :
    Relations κ q (-π) τ σ Y X where
  unit := by linear_combination h.unit
  both := by linear_combination h.both
  left := by linear_combination h.right
  right := by linear_combination h.left
  one := by linear_combination h.one

/-- The whole partial fraction. -/
def expansion (κ q π σ τ X Y : K) (r s : ℕ) : K :=
  (-π)^s * poleSum κ (q*π) σ X r s + π^r * poleSum κ (-(q*π)) τ Y s r

private theorem expansion_symm (κ q π σ τ X Y : K) (r s : ℕ) :
    expansion κ q (-π) τ σ Y X s r = expansion κ q π σ τ X Y r s := by
  simp only [expansion, neg_neg, mul_neg]
  ring

private theorem expansion_order_one {κ q π σ τ X Y : K} (h : Relations κ q π σ τ X Y) :
    ∀ s, expansion κ q π σ τ X Y 1 s = σ*τ^s
  | 0 => by simp [expansion, poleSum, coefficient_zero]
  | 1 => by
    simp [expansion, poleSum, coefficient_zero]
    linear_combination -h.one
  | s+2 => by
    have ih := expansion_order_one h s
    simp only [expansion] at ih ⊢
    rw [poleSum_order_one_step]
    have e (n : ℕ) : poleSum κ (q*π) σ X 1 n = σ*X^(n%2) := by simp [poleSum, coefficient_zero]
    rw [e] at ih ⊢
    rw [show (s+2)%2 = s%2 by omega]
    linear_combination π^2*ih - π*poleSum κ (-(q*π)) τ Y s 1*h.unit - τ^s*h.left

/-- **Partial fractions of `1/(S^r*T^s)`**, unless both orders are zero. -/
theorem expansion_eq {κ q π σ τ X Y : K} (h : Relations κ q π σ τ X Y) :
    ∀ r s, 0 < r+s → expansion κ q π σ τ X Y r s = σ^r*τ^s
  | 0, 0, hs => absurd hs (lt_irrefl 0)
  | 0, s+1, _ => by simp [expansion, poleSum_order_zero, poleSum_empty]
  | 1, s, _ => by simpa using expansion_order_one h s
  | r+2, 0, _ => by simp [expansion, poleSum_order_zero, poleSum_empty]
  | r+2, 1, _ => by
    rw [← expansion_symm, expansion_order_one h.symm]
    ring
  | r+2, s+2, _ => by
    have h1 := expansion_eq h r (s+2) (by omega)
    have h2 := expansion_eq h (r+2) s (by omega)
    have h3 := expansion_eq h (r+1) (s+1) (by omega)
    simp only [expansion] at h1 h2 h3 ⊢
    rw [poleSum_step, poleSum_step]
    linear_combination π^2*(h1+h2-2*q*h3) - σ^r*τ^s*h.both -
      ((-π)^(s+2)*poleSum κ (q*π) σ X r (s+2) + π^(r+2)*poleSum κ (-(q*π)) τ Y s (r+2))*h.unit

end OSR.RubiExtension.PartialFractions
