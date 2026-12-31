module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Split rational coefficients under a reciprocal chart

A factor at the moved center goes to infinity. All other finite roots move
injectively and the only new denominator root is zero, the image of the
old infinity. The statements are field algebra, not dispatcher rules.
-/
namespace OSR.RubiExtension.Toolkit

open Polynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K]

/-- Clear `v^N.natDegree` in `N(s+1/v)`. -/
noncomputable def reciprocalNumerator (N : Polynomial K) (s : K) : Polynomial K :=
  ∑ j ∈ Finset.range (N.natDegree+1), C (N.coeff j)*(C s*X+1)^j*X^(N.natDegree-j)

private theorem eval_reciprocalNumerator (N : Polynomial K) {s x : K} (hx : x ≠ s) :
    let v := (x-s)⁻¹
    (reciprocalNumerator N s).eval v = N.eval x*v^N.natDegree := by
  dsimp only
  have hv : (x-s)⁻¹*x = s*(x-s)⁻¹+1 := by
    field_simp [sub_ne_zero.mpr hx]
    ring
  rw [Polynomial.eval_eq_sum_range x, Finset.sum_mul]
  simp only [reciprocalNumerator, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ N.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← hv, mul_pow]
  calc
    _ = N.coeff j * x^j * ((x-s)⁻¹^j * (x-s)⁻¹^(N.natDegree-j)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj']

private theorem reciprocal_factor {s x r : K} (hx : x ≠ s) (hr : r ≠ s) :
    let v := (x-s)⁻¹
    v*(x-r) = (s-r)*(v-(r-s)⁻¹) := by
  dsimp only
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hr, sub_ne_zero.mpr hr.symm]
  ring

private theorem reciprocal_split_rational_cancel {ι : Type*} {S : Finset ι} {ρ : ι → K} {s : K}
    (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j)
    (n : ι → ℕ) (N : Polynomial K)
    (k : ℕ) (hkE : k ≤ ∑ i ∈ S, n i) (hkN : k ≤ N.natDegree) :
    let T := (S.filter fun i => ρ i ≠ s).insertNone
    let τ (i : Option ι) := i.elim 0 fun j => (ρ j-s)⁻¹
    let e (i : Option ι) := i.elim (N.natDegree-k) n
    Set.Pairwise ↑T (fun i j => τ i ≠ τ j) ∧ ∃ M : Polynomial K,
      ∀ x, x ≠ s → (∀ i ∈ S, x ≠ ρ i) →
      let v := (x-s)⁻¹
      (∀ i ∈ T, v ≠ τ i) ∧
        M.eval v / (∏ i ∈ T, (v-τ i)^e i) = N.eval x / (∏ i ∈ S, (x-ρ i)^n i) := by
  classical
  intro T τ e
  let S₀ := S.filter fun i => ρ i ≠ s
  have hm (i : ι) (h : some i ∈ T) : i ∈ S ∧ ρ i ≠ s := Finset.mem_filter.mp (Finset.some_mem_insertNone.mp h)
  refine ⟨?_,?_⟩
  · intro i hi j hj hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact (inv_ne_zero (sub_ne_zero.mpr (hm j hj).2)).symm
    | some i =>
      cases j with
      | none => exact inv_ne_zero (sub_ne_zero.mpr (hm i hi).2)
      | some j =>
        intro he
        have hij' : i ≠ j := fun h => hij (congrArg some h)
        exact hρ (hm i hi).1 (hm j hj).1 hij' (sub_left_inj.mp (inv_injective he))
  · let L := ∏ i ∈ S₀, (s-ρ i)^n i
    let E := ∑ i ∈ S, n i
    refine ⟨C L⁻¹ * X^(E-k) * reciprocalNumerator N s, ?_⟩
    intro x hs hx v
    have hV : v ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hs)
    have hτ (i : ι) (hi : i ∈ S) : v ≠ (ρ i-s)⁻¹ := by
      intro he
      exact hx i hi (sub_left_inj.mp (inv_injective he))
    have ht : ∀ i ∈ T, v ≠ τ i := by
      intro i hi
      cases i with
      | none => exact hV
      | some i => exact hτ i (hm i hi).1
    refine ⟨ht,?_⟩
    have hL : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2.symm)
    have hD : (∏ i ∈ S, (x-ρ i)^n i)*v^E = L*(∏ i ∈ S₀, (v-(ρ i-s)⁻¹)^n i) := by
      unfold E L
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      rw [← mul_pow]
      by_cases hi : ρ i = s
      · rw [ite_eq_right (not_not.mpr hi), hi]
        change ((x-s)*(x-s)⁻¹)^n i = 1
        rw [mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_pow]
      · rw [ite_eq_left hi, mul_comm (x-ρ i) v, reciprocal_factor hs hi, mul_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X, T, Finset.prod_insertNone]
    simp only [τ, e, Option.elim_none, Option.elim_some, sub_zero]
    rw [eval_reciprocalNumerator N hs]
    have hD₀ : (∏ i ∈ S, (x-ρ i)^n i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      pow_ne_zero _ (sub_ne_zero.mpr (hx i hi))
    have hh : (∏ i ∈ S₀, (v-(ρ i-s)⁻¹)^n i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      pow_ne_zero _ (sub_ne_zero.mpr (hτ i (Finset.mem_filter.mp hi).1))
    change _ / (v^(N.natDegree-k) * (∏ i ∈ S₀, (v-(ρ i-s)⁻¹)^n i)) = _
    field_simp [hL, hV, hD₀, hh]
    simp only [one_div]

    have hp : v^(E-k)*v^N.natDegree = v^E*v^(N.natDegree-k) := by
      rw [← pow_add, ← pow_add]
      congr 1
      change k ≤ E at hkE
      omega
    linear_combination v^(N.natDegree-k) * N.eval x * hD +
      (∏ i ∈ S, (x-ρ i)^n i) * N.eval x * hp

/-- Transport the split rational coefficient without canceling powers of the
reciprocal coordinate. `none` indexes the image of old infinity. -/
theorem reciprocal_split_rational_uniform {ι : Type*} {S : Finset ι} {ρ : ι → K} {s : K}
    (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j)
    (n : ι → ℕ) (N : Polynomial K) :
    let T := (S.filter fun i => ρ i ≠ s).insertNone
    let τ (i : Option ι) := i.elim 0 fun j => (ρ j-s)⁻¹
    let e (i : Option ι) := i.elim N.natDegree n
    Set.Pairwise ↑T (fun i j => τ i ≠ τ j) ∧ ∃ M : Polynomial K,
      ∀ x, x ≠ s → (∀ i ∈ S, x ≠ ρ i) →
      let v := (x-s)⁻¹
      (∀ i ∈ T, v ≠ τ i) ∧
        M.eval v / (∏ i ∈ T, (v-τ i)^e i) = N.eval x / (∏ i ∈ S, (x-ρ i)^n i) := by
  simpa only [Nat.sub_zero] using reciprocal_split_rational_cancel (s := s) hρ n N 0 (Nat.zero_le _) (Nat.zero_le _)

/-- Cancel the powers of the reciprocal coordinate before reduction. The
`none` order is zero if the original coefficient has no pole at infinity. -/
theorem reciprocal_split_rational_reduced {ι : Type*} {S : Finset ι} {ρ : ι → K} {s : K}
    (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j)
    (n : ι → ℕ) (N : Polynomial K) :
    let T := (S.filter fun i => ρ i ≠ s).insertNone
    let τ (i : Option ι) := i.elim 0 fun j => (ρ j-s)⁻¹
    let e (i : Option ι) := i.elim (N.natDegree-∑ i ∈ S, n i) n
    Set.Pairwise ↑T (fun i j => τ i ≠ τ j) ∧ ∃ M : Polynomial K,
      ∀ x, x ≠ s → (∀ i ∈ S, x ≠ ρ i) →
      let v := (x-s)⁻¹
      (∀ i ∈ T, v ≠ τ i) ∧
        M.eval v / (∏ i ∈ T, (v-τ i)^e i) = N.eval x / (∏ i ∈ S, (x-ρ i)^n i) := by
  let k := min (∑ i ∈ S, n i) N.natDegree
  have he : N.natDegree-k = N.natDegree-∑ i ∈ S, n i := by dsimp [k]; omega
  simpa only [he] using reciprocal_split_rational_cancel (s := s) hρ n N k (min_le_left ..) (min_le_right ..)

/-- Evaluate the fixed reciprocal rational coefficient at a regular point. -/
theorem reciprocal_split_rational {ι : Type*} {S : Finset ι} {ρ : ι → K} {s x : K}
    (hs : x ≠ s) (hρ : Set.Pairwise ↑S fun i j => ρ i ≠ ρ j) (hx : ∀ i ∈ S, x ≠ ρ i)
    (n : ι → ℕ) (N : Polynomial K) :
    let v := (x-s)⁻¹
    let T := (S.filter fun i => ρ i ≠ s).insertNone
    let τ (i : Option ι) := i.elim 0 fun j => (ρ j-s)⁻¹
    let e (i : Option ι) := i.elim N.natDegree n
    Set.Pairwise ↑T (fun i j => τ i ≠ τ j) ∧ (∀ i ∈ T, v ≠ τ i) ∧
      ∃ M : Polynomial K,
        M.eval v / (∏ i ∈ T, (v-τ i)^e i) = N.eval x / (∏ i ∈ S, (x-ρ i)^n i) := by
  obtain ⟨hT,M,h⟩ := reciprocal_split_rational_uniform (s := s) hρ n N
  exact ⟨hT,(h x hs hx).1,M,(h x hs hx).2⟩

end OSR.RubiExtension.Toolkit
