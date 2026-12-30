module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Real normalization before choosing the elliptic chart -/
namespace OSR.RubiExtension.Toolkit

open scoped BigOperators

theorem sorted_three_factors (ρ : Fin 3 → ℝ) (hρ : Function.Injective ρ) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧
      ∀ t : ℝ, (∏ i, (t-ρ i)) = (t-a)*(t-b)*(t-c) := by
  let l := List.ofFn ρ
  let L := l.mergeSort (· ≤ ·)
  have hp : L.Perm l := List.mergeSort_perm _ _
  have hn : L.Nodup := hp.nodup_iff.mpr (List.nodup_ofFn_ofInjective hρ)
  have hs : L.SortedLT := (List.pairwise_mergeSort' (· ≤ ·) l).sortedLE.sortedLT_of_nodup hn
  have hLen : L.length = 3 := by rw [hp.length_eq]; simp [l]
  obtain ⟨a,b,c,he⟩ := List.length_eq_three.mp hLen
  have hord := hs.pairwise
  rw [he] at hord
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, and_true] at hord
  have hab := hord.1 b (Or.inl rfl)
  have hbc := hord.2.1 c rfl
  refine ⟨a,b,c,hab,hbc,fun t => ?_⟩
  have h := (hp.map (t - ·)).prod_eq
  rw [he] at h
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  simpa [l, List.map_ofFn, List.prod_ofFn, mul_assoc] using h.symm

theorem sorted_four_factors (ρ : Fin 4 → ℝ) (hρ : Function.Injective ρ) :
    ∃ s a b c : ℝ, s < a ∧ a < b ∧ b < c ∧
      ∀ t : ℝ, (∏ i, (t-ρ i)) = (t-s)*(t-a)*(t-b)*(t-c) := by
  let l := List.ofFn ρ
  let L := l.mergeSort (· ≤ ·)
  have hp : L.Perm l := List.mergeSort_perm _ _
  have hn : L.Nodup := hp.nodup_iff.mpr (List.nodup_ofFn_ofInjective hρ)
  have hs : L.SortedLT := (List.pairwise_mergeSort' (· ≤ ·) l).sortedLE.sortedLT_of_nodup hn
  have hLen : L.length = 4 := by rw [hp.length_eq]; simp [l]
  obtain ⟨s,a,b,c,he⟩ := List.length_eq_four.mp hLen
  have hord := hs.pairwise
  rw [he] at hord
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, and_true] at hord
  have hsa := hord.1 a (Or.inl rfl)
  have hab := hord.2.1 b (Or.inl rfl)
  have hbc := hord.2.2.1 c rfl
  refine ⟨s,a,b,c,hsa,hab,hbc,fun t => ?_⟩
  have h := (hp.map (t - ·)).prod_eq
  rw [he] at h
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  simpa [l, List.map_ofFn, List.prod_ofFn, mul_assoc] using h.symm

private theorem zpow_nat_ratio {R : Type*} [Field R] (x : R) (e : ℤ) :
    x^e = x^e.toNat/x^(-e).toNat := by
  cases e with
  | ofNat j => simp
  | negSucc j => simp [zpow_negSucc, div_eq_mul_inv]

open Polynomial in
theorem split_zpow_polynomial {ι : Type*} [Fintype ι] {R : Type*} [Field R]
    (ρ : ι → R) (e : ι → ℤ) (k t : R) :
    let N : Polynomial R := C k * ∏ i, (X-C (ρ i))^(e i).toNat
    N.eval t / (∏ i, (t-ρ i)^(-(e i)).toNat) = k * ∏ i, (t-ρ i)^e i := by
  simp only [eval_mul,eval_C,eval_prod,eval_pow,eval_sub,eval_X,mul_div_assoc]
  rw [← Finset.prod_div_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (zpow_nat_ratio _ _).symm

theorem real_half_order {u : ℝ} (hu : 0 < u) (p : ℤ) :
    u^((1/2 : ℝ)+(p : ℝ)) = u^(p+1)/Real.sqrt u := by
  have hr := (Real.sqrt_pos.mpr hu).ne'
  rw [Real.rpow_add_intCast hu.ne', ← Real.sqrt_eq_rpow, zpow_add_one₀ hu.ne']
  rw [← Real.sq_sqrt hu.le, pow_two]
  field_simp [hr]
  exact Real.sq_sqrt (sq_nonneg _)

end OSR.RubiExtension.Toolkit
