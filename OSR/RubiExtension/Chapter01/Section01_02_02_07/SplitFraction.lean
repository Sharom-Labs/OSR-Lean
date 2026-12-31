module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.ReciprocalFraction
import Mathlib.Tactic.Lemma

@[expose] public section

/-! # Rational denominator for a squarefree split reciprocal cubic -/
namespace OSR.RubiExtension.QuarticQuotients

open Polynomial
open scoped BigOperators

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

noncomputable section

/-- Only old infinity, at `u=0`, is not a branch point. -/
def splitPoles (r s t : K) : Fin 4 → K := ![r,s,t,0]

def splitOrders (m k M j : ℤ) : Fin 4 → ℤ := ![m,k,k,-(M+j)]

omit [CharZero K] in
lemma split_poles_injective {r s t : K} (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) : Function.Injective (splitPoles r s t) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [splitPoles]

/-- Any exact factorization of the homogeneous quadratic yields the same
rational presentation, independent of the order of its two roots. -/
theorem split_weight_fraction {ν : ℕ} (p : Fin (ν+1) → K) (m j k : ℤ)
    {a b c d e x r s t γ δ : K} (he : e ≠ 0) (hD : linear d e (x^2) ≠ 0)
    (hL : ∀ u, 1-d*u = γ*(u-r))
    (hQ : ∀ u, homogeneousQuadratic a b c (1-d*u) (e*u) = δ*((u-s)*(u-t))) :
    let u := reciprocalCoordinate d e x
    let M := m + (ν : ℤ) + 2*k
    let h := -(γ^m * δ^k)/(2*e*e^M)
    let poles := splitPoles r s t
    let orders := splitOrders m k M j
    let N := fractionNumerator Finset.univ (fun i => X - C (poles i)) orders (C h * homogeneousNumerator p d e)
    N.eval u / (∏ i, (u-poles i) ^ (-(orders i)).toNat) =
      sourceMultiplier a b c d e (coefficientsPolynomial p).eval m j k x := by
  intro u M h poles orders N
  have hf := evaluate_fractionNumerator (Finset.univ : Finset (Fin 4))
    (fun i => X - C (poles i)) orders (C h * homogeneousNumerator p d e) u
  simp only [eval_sub, eval_X, eval_C] at hf
  change N.eval u / (∏ i, (u-poles i) ^ (-(orders i)).toNat) = _ at hf
  rw [hf, reciprocal_factored_multiplier p m j k he hD (hL _) (hQ _)]
  simp only [poles, orders, splitPoles, splitOrders, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_succ, sub_zero, mul_one, mul_zpow]
  change (C h * homogeneousNumerator p d e).eval u * ((u-r)^m * ((u-s)^k * ((u-t)^k * u^(-(M+j))))) = _
  ring

end
end OSR.RubiExtension.QuarticQuotients
