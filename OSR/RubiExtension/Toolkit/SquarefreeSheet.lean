module

public import OSR.RubiExtension.Toolkit.RationalGerm
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-! # Removing even multiplicities from a polynomial radicand

The multiplicities are of whole ground-field factors. The local sheet is
obtained by division by the square factor, not by taking a new principal
root. This is a normalization theorem, not a dispatcher instruction.
-/
namespace OSR.RubiExtension.Toolkit

open Polynomial Filter Topology
open scoped BigOperators

/-- Put even multiplicities in a monic square, keeping every remaining
factor whole and preserving the constant leading coefficient. -/
theorem polynomial_squarefree_decomposition {K : Type*} [Field K]
    {P : Polynomial K} (hP : P ≠ 0) :
    ∃ S Q : Polynomial K, S.Monic ∧ Squarefree Q ∧ P = S^2*Q := by
  classical
  let M := UniqueFactorizationMonoid.normalizedFactors P
  let n (G : Polynomial K) := M.count G
  let T := M.toFinset
  let T₁ := T.filter fun i => n i % 2 = 1
  let S := ∏ i ∈ T, i^(n i/2)
  let Q := C P.leadingCoeff * ∏ i ∈ T₁, i
  have hG (G : Polynomial K) (h : G ∈ T) : Irreducible G ∧ G.Monic ∧ G ∣ P :=
    (Polynomial.mem_normalizedFactors_iff hP).mp (Multiset.mem_toFinset.mp h)
  have hcop : Set.Pairwise (↑T₁ : Set (Polynomial K)) (fun i j => IsRelPrime i j) := by
    intro i hi j hj hij
    have hi' := hG i (Finset.mem_filter.mp hi).1
    have hj' := hG j (Finset.mem_filter.mp hj).1
    refine (hi'.1.coprime_iff_not_dvd.mpr fun h => hij ?_).isRelPrime
    exact eq_of_monic_of_associated hi'.2.1 hj'.2.1 (hi'.1.associated_of_dvd hj'.1 h)
  have hQ : Squarefree (∏ i ∈ T₁, i) :=
    Finset.squarefree_prod_of_pairwise_isCoprime hcop fun i hi => (hG i (Finset.mem_filter.mp hi).1).1.squarefree
  have hu : IsUnit (C P.leadingCoeff) := (leadingCoeff_ne_zero.mpr hP).isUnit.map C
  refine ⟨S,Q,monic_prod_of_monic _ _ fun i hi => (hG i hi).2.1.pow _,
    squarefree_mul_iff.mpr ⟨hu.isRelPrime_left, hu.squarefree, hQ⟩, ?_⟩
  calc
    P = C P.leadingCoeff * M.prod := (leadingCoeff_mul_prod_normalizedFactors P).symm
    _ = C P.leadingCoeff * (∏ i ∈ T, i^(n i/2))^2*(∏ i ∈ T₁, i) := by
      rw [Finset.prod_multiset_count, ← Finset.prod_pow, mul_assoc, Finset.prod_filter,
        ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : n i % 2 = 1
      · rw [ite_eq_left h, ← pow_mul, ← pow_succ]
        congr 1
        change n i = _
        omega
      · rw [ite_eq_right h, mul_one, ← pow_mul]
        congr 1
        change n i = _
        omega
    _ = S^2*Q := by dsimp [S,Q]; ac_rfl

/-- A meeting of two labeled branch roots makes the monic product
non-squarefree, including a binomial root meeting the monomial root. -/
theorem not_squarefree_split_collision {ι K : Type*} [Field K]
    (T : Finset ι) (ρ : ι → K) (q : K) {i j : ι}
    (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) (he : ρ i = ρ j) :
    ¬ Squarefree (C q * ∏ k ∈ T, (X-C (ρ k))) := by
  classical
  let f (k : ι) := X-C (ρ k)
  have hJ : j ∈ T.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
  intro hs
  have hu : IsUnit (f i) := by
    refine hs (f i) ⟨C q * ∏ k ∈ (T.erase i).erase j, f k, ?_⟩
    change C q * (∏ k ∈ T, f k) = _
    rw [← T.mul_prod_erase f hi, ← (T.erase i).mul_prod_erase f hJ]
    have h : f j = f i := by simp only [f,he]
    rw [h]
    ac_rfl
  have hd := degree_eq_zero_of_isUnit hu
  rw [show (f i).degree = 1 by simp [f]] at hd
  exact one_ne_zero hd

/-- If a radicand of degree at most four has a repeated factor, its
squarefree part has degree at most two. In particular this does not require
choosing roots, or deciding which pair of radicand factors collided. -/
theorem polynomial_collision_low_degree {K : Type*} [Field K]
    {P : Polynomial K} (hP : P ≠ 0) (hd : P.natDegree ≤ 4) (hc : ¬Squarefree P) :
    ∃ S Q : Polynomial K, S.Monic ∧ Squarefree Q ∧ P = S^2*Q ∧ Q.natDegree ≤ 2 := by
  obtain ⟨S,Q,hS,hQ,he⟩ := polynomial_squarefree_decomposition hP
  have hS₀ : S.natDegree ≠ 0 := by
    intro h
    have h₁ : S = 1 := by
      rw [eq_C_of_natDegree_eq_zero h]
      have hcoeff := hS.coeff_natDegree
      rw [h] at hcoeff
      simp [hcoeff]
    apply hc
    simpa only [he, h₁, one_pow, one_mul] using hQ
  have hdeg : P.natDegree = 2*S.natDegree + Q.natDegree := by
    rw [he, natDegree_mul (pow_ne_zero _ hS.ne_zero) hQ.ne_zero, natDegree_pow]
  exact ⟨S,Q,hS,hQ,he,by omega⟩

/-- Divide the original sheet by the removed square factor. At a regular
point, division by that factor cannot introduce a pole. The rational
coefficient acquires exactly the same divisor as the sheet. -/
theorem normalize_polynomial_sheet {K : Type*} [NontriviallyNormedField K]
    {x : K} {Y : K → K} {P S Q : Polynomial K}
    (hY : Y x ≠ 0) (hYd : DifferentiableAt K Y x)
    (hs : (fun t => Y t^2) =ᶠ[𝓝 x] P.eval) (hP : P = S^2*Q) :
    let Z (t : K) := Y t / S.eval t
    S.eval x ≠ 0 ∧ Z x ≠ 0 ∧ DifferentiableAt K Z x ∧ (fun t => Z t^2) =ᶠ[𝓝 x] Q.eval := by
  intro Z
  have hS : S.eval x ≠ 0 := by
    intro he
    exact (pow_ne_zero 2 hY) (by rw [show Y x ^ 2 = P.eval x from hs.self_of_nhds,hP,eval_mul,eval_pow,he,zero_pow two_ne_zero,zero_mul])
  refine ⟨hS, div_ne_zero hY hS, hYd.div (S.hasDerivAt x).differentiableAt hS, ?_⟩
  filter_upwards [hs,(Polynomial.continuousAt S).eventually_ne hS] with t ht hn
  change (Y t/S.eval t)^2 = Q.eval t
  rw [div_pow,ht,hP,eval_mul,eval_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]

end OSR.RubiExtension.Toolkit
