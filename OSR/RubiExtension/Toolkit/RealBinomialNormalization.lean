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

private theorem prod_zpow_same_base {ι K : Type*} [Field K] (T : Finset ι)
    (e : ι → ℤ) (u : K) (h : u ≠ 0 ∨ ∀ i ∈ T, 0 ≤ e i) :
    (∏ i ∈ T, u^(e i)) = u^(∑ i ∈ T, e i) := by
  classical
  by_cases hu : u = 0
  · have h' := h.resolve_left (not_not.mpr hu)
    have hs : 0 ≤ ∑ i ∈ T, e i := Finset.sum_nonneg h'
    calc
      _ = ∏ i ∈ T, u^(e i).toNat := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [← zpow_natCast, Int.toNat_of_nonneg (h' i hi)]
      _ = u^(∑ i ∈ T, (e i).toNat) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = _ := by
        rw [← zpow_natCast, Nat.cast_sum]
        congr 1
        exact Finset.sum_congr rfl fun i hi => Int.toNat_of_nonneg (h' i hi)
  · clear h
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hu]

open Polynomial in
/-- Collect signed integral orders at equal roots, before making the
numerator and denominator. A fiber containing only nonnegative orders
may meet the evaluation point. A negative source order still requires
its base to be nonzero, even if the collected order is nonnegative. -/
theorem split_collected_zpow_polynomial {ι K : Type*} [Field K] [DecidableEq K]
    (S : Finset ι) (ρ : ι → K) (e : ι → ℤ) (k t : K)
    (h : ∀ i ∈ S, e i < 0 → t ≠ ρ i) :
    let T := S.image ρ
    let E (v : K) := ∑ i ∈ S with ρ i = v, e i
    let N : Polynomial K := C k * ∏ v ∈ T, (X-C v)^(E v).toNat
    let D := T.filter fun v => E v < 0
    (∀ v ∈ D, t ≠ v) ∧
      N.eval t / (∏ v ∈ D, (t-v)^(-(E v)).toNat) = k * ∏ i ∈ S, (t-ρ i)^e i := by
  intro T E N D
  have hz (v : K) (hv : t = v) (i : ι) (hi : i ∈ S.filter (fun i => ρ i = v)) : 0 ≤ e i := by
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    exact le_of_not_gt fun hn => h i hi hn (hv.trans he.symm)
  refine ⟨?_,?_⟩
  · intro v hv he
    exact (Finset.mem_filter.mp hv).2.not_ge (Finset.sum_nonneg (hz v he))
  · have hD : (∏ v ∈ D, (t-v)^(-(E v)).toNat) = ∏ v ∈ T, (t-v)^(-(E v)).toNat := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : E v < 0
      · simp [hv]
      · have he : (-(E v)).toNat = 0 := by omega
        simp [hv,he]
    rw [hD]
    simp only [N,eval_mul,eval_C,eval_prod,eval_pow,eval_sub,eval_X,mul_div_assoc]
    rw [← Finset.prod_div_distrib]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (t := T) (fun i => Finset.mem_image_of_mem ρ)
      (fun i => (t-ρ i)^e i)]
    apply Finset.prod_congr rfl
    intro v _
    rw [← zpow_nat_ratio]
    have he : (∏ i ∈ S with ρ i = v, (t-ρ i)^e i) = ∏ i ∈ S with ρ i = v, (t-v)^e i :=
      Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [he,prod_zpow_same_base]
    by_cases hv : t = v
    · exact Or.inr (hz v hv)
    · exact Or.inl (sub_ne_zero.mpr hv)

theorem real_half_order {u : ℝ} (hu : 0 < u) (p : ℤ) :
    u^((1/2 : ℝ)+(p : ℝ)) = u^(p+1)/Real.sqrt u := by
  have hr := (Real.sqrt_pos.mpr hu).ne'
  rw [Real.rpow_add_intCast hu.ne', ← Real.sqrt_eq_rpow, zpow_add_one₀ hu.ne']
  rw [← Real.sq_sqrt hu.le, pow_two]
  field_simp [hr]
  exact Real.sq_sqrt (sq_nonneg _)

end OSR.RubiExtension.Toolkit
