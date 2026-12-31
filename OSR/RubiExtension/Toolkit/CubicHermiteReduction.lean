module

public import Mathlib.Algebra.Squarefree.Basic
public import OSR.RubiExtension.Toolkit.RationalGerm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Toolkit.FiniteHermite
import OSR.RubiExtension.Toolkit.PolynomialHermite

@[expose] public section

/-! # Composing finite-pole and polynomial Hermite reduction

The input gives monic, pairwise coprime factors, not their roots. The
reduction can therefore retain an irreducible real quadratic whole.
-/
namespace OSR.RubiExtension.Toolkit

open Polynomial
open scoped BigOperators

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
/-- Partial fractions can be evaluated in the coefficient field at any
regular point; there is no need for the evaluation map to be injective. -/
theorem evaluated_partial_fractions_uniform {ι : Type*} {s : Finset ι} {G : ι → Polynomial K}
    (hG : ∀ i ∈ s, (G i).Monic)
    (hcop : Set.Pairwise ↑s fun i j => IsCoprime (G i) (G j))
    (n : ι → ℕ) (N : Polynomial K) :
    ∃ (Q : Polynomial K) (R : (i : ι) → Fin (n i) → Polynomial K),
      (∀ i ∈ s, ∀ j, (R i j).degree < (G i).degree) ∧
      ∀ x, (∀ i ∈ s, (G i).eval x ≠ 0) →
      N.eval x / (∏ i ∈ s, (G i).eval x ^ n i) =
        Q.eval x + ∑ i ∈ s, ∑ j : Fin (n i), (R i j).eval x / (G i).eval x ^ (j.val+1) := by
  classical
  obtain ⟨Q,T,hT,hN⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow N hG hcop n
  refine ⟨Q, fun i j => T i j.rev, fun i hi j => hT i hi j.rev, ?_⟩
  intro x hx
  let g (i : ι) := (G i).eval x
  have he := congrArg (eval x) hN
  simp only [eval_add, eval_mul, eval_prod, eval_pow, eval_finsetSum] at he
  change N.eval x = Q.eval x * (∏ i ∈ s, g i ^ n i) +
    ∑ i ∈ s, ∑ j : Fin (n i), (T i j).eval x * g i ^ j.val * ∏ k ∈ s.erase i, g k ^ n k at he
  change N.eval x / (∏ i ∈ s, g i ^ n i) = _
  rw [he, add_div, mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hx i hi)),
    add_right_inj, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_div, ← Equiv.sum_comp Fin.revPerm]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [Fin.revPerm_apply, ← Finset.mul_prod_erase s (fun k => g k ^ n k) hi, mul_div_mul_right _ _
    (Finset.prod_ne_zero_iff.mpr fun k hk => pow_ne_zero _ (hx k (Finset.mem_of_mem_erase hk)))]
  have hj : j.rev.val + (j.val+1) = n i := by simp only [Fin.val_rev]; omega
  have hh := congrArg (fun k : ℕ => g i ^ k) hj.symm
  rw [hh, pow_add, mul_comm (eval x (T i j.rev)), mul_div_mul_left _ _ (pow_ne_zero j.rev.val (hx i hi))]

omit [CharZero K] in
/-- Partial fractions can be evaluated in the coefficient field at any
regular point; there is no need for the evaluation map to be injective. -/
theorem evaluated_partial_fractions {ι : Type*} {s : Finset ι} {G : ι → Polynomial K}
    {x : K} (hG : ∀ i ∈ s, (G i).Monic)
    (hcop : Set.Pairwise ↑s fun i j => IsCoprime (G i) (G j))
    (hx : ∀ i ∈ s, (G i).eval x ≠ 0) (n : ι → ℕ) (N : Polynomial K) :
    ∃ (Q : Polynomial K) (R : (i : ι) → Fin (n i) → Polynomial K),
      (∀ i ∈ s, ∀ j, (R i j).degree < (G i).degree) ∧
      N.eval x / (∏ i ∈ s, (G i).eval x ^ n i) =
        Q.eval x + ∑ i ∈ s, ∑ j : Fin (n i), (R i j).eval x / (G i).eval x ^ (j.val+1) := by
  obtain ⟨Q,R,hR,h⟩ := evaluated_partial_fractions_uniform hG hcop n N
  exact ⟨Q,R,hR,h x hx⟩

private theorem hermite_partial_term_uniform {P G N : Polynomial K}
    (hP : Squarefree P) (hG : G.Monic)
    (hf : G ∣ P ∨ Squarefree G ∧ IsCoprime P G) (n : ℕ) :
    ∃ (B : K → K) (Q R : Polynomial K), R.degree < G.degree ∧ (G ∣ P → R = 0) ∧
      ∀ {x : K}, G.eval x ≠ 0 → RationalGerm x B ∧ ∀ {Y : K → K}, Y x ≠ 0 → Y x ^ 2 = P.eval x →
        HasDerivAt Y (P.derivative.eval x/(2*Y x)) x →
        HasDerivAt (fun t => B t * Y t)
          ((N.eval x / G.eval x ^ (n+1) - (Q.eval x + R.eval x/G.eval x))/Y x) x := by
  by_cases hd : G ∣ P
  · obtain ⟨S,rfl⟩ := hd
    obtain ⟨B,Q,hB⟩ := hermite_remove_branch_orders_rational_uniform hG hP (n+1) N
    have hdeg := degree_modByMonic_lt (0 : Polynomial K) hG
    refine ⟨B,Q,0,by simpa using hdeg,fun _ => rfl, ?_⟩
    intro x hx
    obtain ⟨hBr,hBd'⟩ := hB hx
    refine ⟨hBr,?_⟩
    intro Y hY hs hy
    have hBd := hBd' hY hs hy
    exact hBd.congr_deriv (by simp [sub_div])
  · obtain ⟨hSq,hcop⟩ := hf.resolve_left hd
    obtain ⟨B,S,hB⟩ := hermite_remove_nonbranch_orders_rational_uniform hG hSq hcop n N
    refine ⟨B,S /ₘ G,S %ₘ G, degree_modByMonic_lt S hG,fun h => absurd h hd, ?_⟩
    intro x hx
    obtain ⟨hBr,hBd'⟩ := hB hx
    refine ⟨hBr,?_⟩
    intro Y hY hs hy
    have hBd := hBd' hY hs hy
    obtain he := congrArg (eval x) (modByMonic_add_div S G)
    simp only [eval_add, eval_mul] at he
    refine hBd.congr_deriv ?_
    rw [← he, add_div, mul_div_cancel_left₀ _ hx]
    ring

/-- Composition for any number of finite poles. Branch poles leave no
simple residue; nonbranch poles leave only proper terms of order one. -/
theorem hermite_reduce_rational_finite_uniform {ι : Type*} {s : Finset ι} {G : ι → Polynomial K}
    {P : Polynomial K} (hP : Squarefree P)
    (hG : ∀ i ∈ s, (G i).Monic)
    (hcop : Set.Pairwise ↑s fun i j => IsCoprime (G i) (G j))
    (hf : ∀ i ∈ s, G i ∣ P ∨ Squarefree (G i) ∧ IsCoprime P (G i))
    (n : ι → ℕ) (N : Polynomial K) :
    ∃ (B : K → K) (Q : Polynomial K) (R : (i : ι) → Fin (n i) → Polynomial K),
      (∀ i ∈ s, ∀ j, (R i j).degree < (G i).degree ∧ (G i ∣ P → R i j = 0)) ∧
      ∀ {x : K}, (∀ i ∈ s, (G i).eval x ≠ 0) → RationalGerm x B ∧ ∀ {Y : K → K}, Y x ≠ 0 → Y x ^ 2 = P.eval x →
        HasDerivAt Y (P.derivative.eval x/(2*Y x)) x →
      HasDerivAt (fun t => B t * Y t)
        ((N.eval x / (∏ i ∈ s, (G i).eval x ^ n i) -
          (Q.eval x + ∑ i ∈ s, ∑ j : Fin (n i), (R i j).eval x/(G i).eval x))/Y x) x := by
  classical
  obtain ⟨Q₀,T,-,he⟩ := evaluated_partial_fractions_uniform hG hcop n N
  have step (i : ι) (j : Fin (n i)) : ∃ (B : K → K) (Q R : Polynomial K), i ∈ s →
      R.degree < (G i).degree ∧ (G i ∣ P → R = 0) ∧
      ∀ {x : K}, (G i).eval x ≠ 0 → RationalGerm x B ∧ ∀ {Y : K → K}, Y x ≠ 0 → Y x ^ 2 = P.eval x →
        HasDerivAt Y (P.derivative.eval x/(2*Y x)) x →
        HasDerivAt (fun t => B t * Y t)
          (((T i j).eval x / (G i).eval x ^ (j.val+1) - (Q.eval x + R.eval x/(G i).eval x))/Y x) x := by
    by_cases hi : i ∈ s
    · obtain ⟨B,Q,R,h₁,h₂,h₃⟩ := hermite_partial_term_uniform (N := T i j) hP (hG i hi) (hf i hi) j.val
      exact ⟨B,Q,R,fun _ => ⟨h₁,h₂,h₃⟩⟩
    · exact ⟨0,0,0,fun h => (hi h).elim⟩
  choose B Q R h using step
  refine ⟨fun t => ∑ i ∈ s, ∑ j, B i j t, Q₀ + ∑ i ∈ s, ∑ j, Q i j, R,
    fun i hi j => ⟨(h i j hi).1,(h i j hi).2.1⟩, ?_⟩
  intro x hx
  refine ⟨RationalGerm.sum fun i hi => RationalGerm.sum (s := Finset.univ) fun j _ =>
    ((h i j hi).2.2 (hx i hi)).1, ?_⟩
  intro Y hY hs hy
  have hd := HasDerivAt.fun_sum (u := s) fun i hi =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ((h i j hi).2.2 (hx i hi)).2 hY hs hy
  convert hd using 1
  · funext t
    simp only [Finset.sum_mul]
  · rw [he x hx,eval_add,add_assoc,add_sub_add_left_eq_sub]
    simp_rw [eval_finsetSum, sub_div, add_div, Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Finite reduction specialized to the given regular point. -/
theorem hermite_reduce_rational_finite {ι : Type*} {s : Finset ι} {G : ι → Polynomial K}
    {Y : K → K} {P : Polynomial K} {x : K} (hP : Squarefree P)
    (hG : ∀ i ∈ s, (G i).Monic)
    (hcop : Set.Pairwise ↑s fun i j => IsCoprime (G i) (G j))
    (hx : ∀ i ∈ s, (G i).eval x ≠ 0) (hY : Y x ≠ 0)
    (hs : Y x ^ 2 = P.eval x) (hy : HasDerivAt Y (P.derivative.eval x/(2*Y x)) x)
    (hf : ∀ i ∈ s, G i ∣ P ∨ Squarefree (G i) ∧ IsCoprime P (G i))
    (n : ι → ℕ) (N : Polynomial K) :
    ∃ (B : K → K) (Q : Polynomial K) (R : (i : ι) → Fin (n i) → Polynomial K),
      (∀ i ∈ s, ∀ j, (R i j).degree < (G i).degree ∧ (G i ∣ P → R i j = 0)) ∧ RationalGerm x B ∧
      HasDerivAt (fun t => B t * Y t)
        ((N.eval x / (∏ i ∈ s, (G i).eval x ^ n i) -
          (Q.eval x + ∑ i ∈ s, ∑ j : Fin (n i), (R i j).eval x/(G i).eval x))/Y x) x := by
  obtain ⟨B,Q,R,hR,h⟩ := hermite_reduce_rational_finite_uniform hP hG hcop hf n N
  exact ⟨B,Q,R,hR,(h hx).1,(h hx).2 hY hs hy⟩

/-- The squarefree cubic reduction leaves an affine polynomial and only
proper simple nonbranch poles. If the factors are linear, the proper
numerators are constants; a quadratic can remain over the ground field. -/
theorem hermite_reduce_cubic_rational_uniform {ι : Type*} {s : Finset ι} {G : ι → Polynomial K}
    {q₀ q₁ q₂ q₃ : K} (h3 : q₃ ≠ 0)
    (hG : ∀ i ∈ s, (G i).Monic)
    (hcop : Set.Pairwise ↑s fun i j => IsCoprime (G i) (G j))
    (n : ι → ℕ) (N : Polynomial K) :
    let P : Polynomial K := C q₀+C q₁*X+C q₂*X^2+C q₃*X^3
    Squarefree P → (∀ i ∈ s, G i ∣ P ∨ Squarefree (G i) ∧ IsCoprime P (G i)) →
    ∃ (B : K → K) (a b : K) (R : (i : ι) → Fin (n i) → Polynomial K),
      (∀ i ∈ s, ∀ j, (R i j).degree < (G i).degree ∧ (G i ∣ P → R i j = 0)) ∧
      ∀ {x : K}, (∀ i ∈ s, (G i).eval x ≠ 0) → RationalGerm x B ∧ ∀ {Y : K → K}, Y x ≠ 0 →
        Y x ^ 2 = q₀+q₁*x+q₂*x^2+q₃*x^3 →
        HasDerivAt Y ((q₁+2*q₂*x+3*q₃*x^2)/(2*Y x)) x →
      HasDerivAt (fun t => B t * Y t)
        ((N.eval x / (∏ i ∈ s, (G i).eval x ^ n i) -
          (a+b*x+∑ i ∈ s, ∑ j : Fin (n i), (R i j).eval x/(G i).eval x))/Y x) x := by
  intro P hP hf
  obtain ⟨B,Q,R,hR,hB⟩ := hermite_reduce_rational_finite_uniform hP hG hcop hf n N
  obtain ⟨D,a,b,hD⟩ := hermite_reduce_polynomial_rational_uniform h3 Q
  refine ⟨fun t => B t+D t,a,b,R,hR,?_⟩
  intro x hx
  obtain ⟨hBr,hBd'⟩ := hB hx
  obtain ⟨hDr,hDd'⟩ := hD x
  refine ⟨hBr.add hDr, ?_⟩
  intro Y hY hs hy
  have hs' : Y x ^ 2 = P.eval x := by simpa [P] using hs
  have hy' : HasDerivAt Y (P.derivative.eval x/(2*Y x)) x := by
    refine hy.congr_deriv ?_
    congr 1
    simp [P,derivative_mul,derivative_X_pow]
    ring
  have hBd := hBd' hY hs' hy'
  have hDd := hDd' hY hs hy
  convert hBd.fun_add hDd using 1
  · funext; ring
  · ring

/-- Cubic reduction specialized to the given regular point. -/
theorem hermite_reduce_cubic_rational {ι : Type*} {s : Finset ι} {G : ι → Polynomial K}
    {Y : K → K} {x q₀ q₁ q₂ q₃ : K} (h3 : q₃ ≠ 0)
    (hY : Y x ≠ 0) (hs : Y x ^ 2 = q₀+q₁*x+q₂*x^2+q₃*x^3)
    (hy : HasDerivAt Y ((q₁+2*q₂*x+3*q₃*x^2)/(2*Y x)) x)
    (hG : ∀ i ∈ s, (G i).Monic)
    (hcop : Set.Pairwise ↑s fun i j => IsCoprime (G i) (G j))
    (hx : ∀ i ∈ s, (G i).eval x ≠ 0) (n : ι → ℕ) (N : Polynomial K) :
    let P : Polynomial K := C q₀+C q₁*X+C q₂*X^2+C q₃*X^3
    Squarefree P → (∀ i ∈ s, G i ∣ P ∨ Squarefree (G i) ∧ IsCoprime P (G i)) →
    ∃ (B : K → K) (a b : K) (R : (i : ι) → Fin (n i) → Polynomial K),
      (∀ i ∈ s, ∀ j, (R i j).degree < (G i).degree ∧ (G i ∣ P → R i j = 0)) ∧ RationalGerm x B ∧
      HasDerivAt (fun t => B t * Y t)
        ((N.eval x / (∏ i ∈ s, (G i).eval x ^ n i) -
          (a+b*x+∑ i ∈ s, ∑ j : Fin (n i), (R i j).eval x/(G i).eval x))/Y x) x := by
  intro P hP hf
  obtain ⟨B,a,b,R,hR,h⟩ := hermite_reduce_cubic_rational_uniform h3 hG hcop n N hP hf
  exact ⟨B,a,b,R,hR,(h hx).1,(h hx).2 hY hs hy⟩

end OSR.RubiExtension.Toolkit
