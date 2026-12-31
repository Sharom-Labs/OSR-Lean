module

public import OSR.RubiExtension.Toolkit.CubicHermiteReduction
public import OSR.RubiExtension.Toolkit.LegendrePolynomial
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Hermite reduction with split denominators in Legendre coordinates -/
namespace OSR.RubiExtension.Toolkit

open Polynomial
open scoped BigOperators

/-- Specialize the cubic Hermite reduction to distinct linear factors.
A branch pole has no simple residual. The algebraic boundary is rational
wherever the input denominator factors are nonzero, even at a branch. -/
theorem legendre_split_hermite_uniform {K : Type} [NontriviallyNormedField K] [CharZero K]
    {ι : Type*} {s : Finset ι} {ρ : ι → K} {k : K}
    (hk₀ : k ≠ 0) (hk₁ : k ≠ 1)
    (hρ : Set.InjOn ρ ↑s) (n : ι → ℕ) (N : Polynomial K) :
    ∃ (B : K → K) (a b : K) (r : ι → K),
      (∀ i ∈ s, r i ≠ 0 → ρ i*(1-ρ i)*(1-k*ρ i) ≠ 0) ∧
      ∀ {x : K}, (∀ i ∈ s, x ≠ ρ i) → RationalGerm x B ∧
      ∀ {Y : K → K}, Y x ≠ 0 → Y x^2 = x*(1-x)*(1-k*x) →
      HasDerivAt Y ((1-2*(1+k)*x+3*k*x^2)/(2*Y x)) x →
      HasDerivAt (fun t => B t * Y t)
        ((N.eval x / (∏ i ∈ s, (x-ρ i)^n i) - (a+b*x+∑ i ∈ s, r i/(x-ρ i)))/Y x) x := by
  classical
  let P := legendrePolynomial k
  let G (i : ι) : Polynomial K := X-C (ρ i)
  have hG i : (G i).Monic := monic_X_sub_C (ρ i)
  have hcop : Set.Pairwise ↑s fun i j => IsCoprime (G i) (G j) := fun i hi j hj hij =>
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr fun he => hij (hρ hi hj he)).isUnit
  have hf i : G i ∣ P ∨ Squarefree (G i) ∧ IsCoprime P (G i) := by
    have hI : Irreducible (G i) := irreducible_X_sub_C (ρ i)
    rcases hI.isCoprime_or_dvd P with h | h
    · exact Or.inr ⟨hI.squarefree,h.symm⟩
    · exact Or.inl h
  obtain ⟨B,a,b,R,hR,h⟩ := hermite_reduce_cubic_rational_uniform hk₀
    (fun i _ => hG i) hcop n N (legendrePolynomial_squarefree hk₀ hk₁) fun i _ => hf i
  let r i := ∑ j : Fin (n i), (R i j).coeff 0
  have hR₀ (i : ι) (hi : i ∈ s) (j : Fin (n i)) : R i j = C ((R i j).coeff 0) := by
    apply eq_C_of_natDegree_le_zero
    have h := (hR i hi j).1
    rw [show (G i).degree = 1 by exact degree_X_sub_C (ρ i)] at h
    by_cases hne : R i j = 0
    · simp [hne]
    · have ht : (R i j).natDegree < 1 := (natDegree_lt_iff_degree_lt hne).mpr (by simpa using h)
      exact Nat.le_of_lt_succ ht
  have hr (i : ι) (hi : i ∈ s) (hri : r i ≠ 0) : ρ i*(1-ρ i)*(1-k*ρ i) ≠ 0 := by
    intro he
    have hdiv : G i ∣ P := by
      apply (dvd_iff_isRoot).mpr
      change P.eval (ρ i) = 0
      convert he using 1
      simp [P,legendrePolynomial]
      ring
    apply hri
    simp [r, fun j => (hR i hi j).2 hdiv]
  refine ⟨B,a,b,r,hr,?_⟩
  intro x hx
  have hGx i (hi : i ∈ s) : (G i).eval x ≠ 0 := by
    simpa [G,sub_ne_zero] using hx i hi
  obtain ⟨hBr,hB⟩ := h hGx
  refine ⟨hBr,?_⟩
  intro Y hY hs hy
  have hS : Y x ^ 2 = (0:K)+1*x+(-(1+k))*x^2+k*x^3 := by rw [hs]; ring
  have hD : HasDerivAt Y ((1+2*(-(1+k))*x+3*k*x^2)/(2*Y x)) x := by
    refine hy.congr_deriv ?_
    congr 1
    ring
  refine (hB hY hS hD).congr_deriv ?_
  have hrewrite : ∑ i ∈ s, ∑ j : Fin (n i), (R i j).eval x/(G i).eval x =
      ∑ i ∈ s, r i/(x-ρ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show r i/(x-ρ i) = ∑ j : Fin (n i), (R i j).coeff 0/(x-ρ i) by simp [r, Finset.sum_div]]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [congrArg (Polynomial.eval x) (hR₀ i hi j)]
    simp [G]
  rw [hrewrite]
  simp [G]

/-- Specialize the cubic Hermite reduction to distinct linear factors.
A branch pole has no simple residual. -/
theorem legendre_split_hermite {K : Type} [NontriviallyNormedField K] [CharZero K]
    {ι : Type*} {s : Finset ι} {ρ : ι → K} {Y : K → K} {k x : K}
    (hk₀ : k ≠ 0) (hk₁ : k ≠ 1) (hY : Y x ≠ 0)
    (hs : Y x^2 = x*(1-x)*(1-k*x))
    (hy : HasDerivAt Y ((1-2*(1+k)*x+3*k*x^2)/(2*Y x)) x)
    (hρ : Set.InjOn ρ ↑s) (hx : ∀ i ∈ s, x ≠ ρ i) (n : ι → ℕ) (N : Polynomial K) :
    ∃ (B : K → K) (a b : K) (r : ι → K), RationalGerm x B ∧
      (∀ i ∈ s, r i ≠ 0 → ρ i*(1-ρ i)*(1-k*ρ i) ≠ 0) ∧
      HasDerivAt (fun t => B t * Y t)
        ((N.eval x / (∏ i ∈ s, (x-ρ i)^n i) - (a+b*x+∑ i ∈ s, r i/(x-ρ i)))/Y x) x := by
  obtain ⟨B,a,b,r,hr,h⟩ := legendre_split_hermite_uniform hk₀ hk₁ hρ n N
  exact ⟨B,a,b,r,(h hx).1,hr,(h hx).2 hY hs hy⟩

end OSR.RubiExtension.Toolkit
