module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-! # Rational functions regular at the reduction point -/
namespace OSR.RubiExtension.Toolkit

open Polynomial Filter Topology
open scoped BigOperators

variable {K : Type} [NontriviallyNormedField K] {x : K}

/-- A rational function on a neighborhood of `x`, with no denominator
zero there. Equality away from that neighborhood is immaterial. -/
def RationalGerm (x : K) (f : K → K) : Prop :=
  ∃ N D : Polynomial K, D.eval x ≠ 0 ∧ ∀ᶠ t in 𝓝 x, f t = N.eval t/D.eval t

namespace RationalGerm

variable {f g : K → K}

theorem of_quotient (N D : Polynomial K) (hD : D.eval x ≠ 0) :
    RationalGerm x (fun t => N.eval t/D.eval t) := ⟨N,D,hD,.of_forall fun _ => rfl⟩

theorem ofPolynomial (N : Polynomial K) : RationalGerm x N.eval :=
  ⟨N,1,by simp,.of_forall fun t => by simp⟩

theorem constant (c : K) : RationalGerm x (fun _ => c) := by
  simpa using (ofPolynomial (x := x) (C c))

theorem pow (n : ℕ) : RationalGerm x (fun t => t^n) := by
  simpa using (ofPolynomial (x := x) (X^n))

theorem pole_term (N G : Polynomial K) (hG : G.eval x ≠ 0) (n : ℕ) :
    RationalGerm x (fun t => N.eval t/G.eval t^n) := by
  simpa using of_quotient N (G^n) (by simpa using pow_ne_zero n hG)

theorem add (hf : RationalGerm x f) (hg : RationalGerm x g) : RationalGerm x (fun t => f t+g t) := by
  obtain ⟨N,D,hD,hf⟩ := hf
  obtain ⟨M,E,hE,hg⟩ := hg
  refine ⟨N*E+M*D,D*E,by simpa using mul_ne_zero hD hE,?_⟩
  filter_upwards [hf,hg,(Polynomial.continuousAt D).eventually_ne hD,(Polynomial.continuousAt E).eventually_ne hE] with t h₁ h₂ h₃ h₄
  simp only [h₁,h₂,eval_add,eval_mul]
  field_simp [h₃,h₄]

theorem mul (hf : RationalGerm x f) (hg : RationalGerm x g) :
    RationalGerm x (fun t => f t*g t) := by
  obtain ⟨N,D,hD,hf⟩ := hf
  obtain ⟨M,E,hE,hg⟩ := hg
  refine ⟨N*M,D*E,by simpa using mul_ne_zero hD hE,?_⟩
  filter_upwards [hf,hg] with t h₁ h₂
  simp only [h₁,h₂,eval_mul,div_mul_div_comm]

theorem div (hf : RationalGerm x f) (hg : RationalGerm x g) (h : g x ≠ 0) :
    RationalGerm x (fun t => f t/g t) := by
  obtain ⟨M,E,_,hg⟩ := hg
  have hM : M.eval x ≠ 0 := by
    intro he
    exact h (by rw [hg.self_of_nhds,he,zero_div])
  have hi : RationalGerm x (fun t => (g t)⁻¹) :=
    ⟨E,M,hM,hg.mono fun t ht => by change (g t)⁻¹ = _; rw [ht,inv_div]⟩
  simpa only [div_eq_mul_inv] using hf.mul hi

theorem const_mul (hf : RationalGerm x f) (c : K) : RationalGerm x (fun t => c*f t) := by
  obtain ⟨N,D,hD,hf⟩ := hf
  exact ⟨C c*N,D,hD,hf.mono fun t ht => by simp [ht,mul_div_assoc]⟩

theorem sub (hf : RationalGerm x f) (hg : RationalGerm x g) : RationalGerm x (fun t => f t-g t) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem div_const (hf : RationalGerm x f) (c : K) : RationalGerm x (fun t => f t/c) := by
  simpa [div_eq_mul_inv,mul_comm] using hf.const_mul c⁻¹

theorem sum {ι : Type*} {s : Finset ι} {F : ι → K → K} (h : ∀ i ∈ s, RationalGerm x (F i)) :
    RationalGerm x (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (x := x) 0
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Polynomial substitution into a regular rational germ stays rational. -/
theorem poly_comp (hf : RationalGerm x f) (P : Polynomial K) :
    RationalGerm x (fun t => P.eval (f t)) := by
  have hp (n : ℕ) : RationalGerm x (fun t => (f t)^n) := by
    induction n with
    | zero => simpa only [pow_zero] using constant (x := x) (1 : K)
    | succ n ih => simpa only [pow_succ] using ih.mul hf
  have he : (fun t => P.eval (f t)) =
      fun t => ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i*(f t)^i := by
    funext t
    exact eval_eq_sum_range _
  rw [he]
  exact sum fun i _ => (hp i).const_mul (P.coeff i)

/-- Composition preserves rationality and regularity when the outer
coefficient is regular at the image of the anchor. -/
theorem comp (hf : RationalGerm (g x) f) (hg : RationalGerm x g) :
    RationalGerm x (fun t => f (g t)) := by
  obtain ⟨N,D,hD,he⟩ := hf
  have hg' := hg
  obtain ⟨Ng,Dg,hDg,hgEq⟩ := hg'
  have hgEq' : g =ᶠ[𝓝 x] (fun t => Ng.eval t/Dg.eval t) := hgEq
  have hgc : ContinuousAt g x := ((Polynomial.continuousAt Ng).div (Polynomial.continuousAt Dg) hDg).congr hgEq'.symm
  have hcomp := (hg.poly_comp N).div (hg.poly_comp D) hD
  obtain ⟨M,E,hE,hEq⟩ := hcomp
  have hfg : (fun t => f (g t)) =ᶠ[𝓝 x] (fun t => N.eval (g t)/D.eval (g t)) := hgc.eventually he
  exact ⟨M,E,hE,hfg.trans hEq⟩

/-- Negative orders require a nonzero value; nonnegative orders do not.
This is useful when the even powers sit in a rational coefficient and
some integer-order numerator bases vanish at the evaluation point. -/
theorem zpow (hf : RationalGerm x f) (n : ℤ) (hn : n < 0 → f x ≠ 0) :
    RationalGerm x (fun t => (f t)^n) := by
  have hp (k : ℕ) : RationalGerm x (fun t => (f t)^k) := by
    simpa only [eval_X_pow] using hf.poly_comp (X^k)
  cases n with
  | ofNat k => simpa only [show Int.ofNat k = (k : ℤ) from rfl, zpow_natCast] using hp k
  | negSucc k =>
    have h := pow_ne_zero (k+1) (hn (Int.negSucc_lt_zero k))
    simpa only [zpow_negSucc, one_div] using (constant (x := x) (1 : K)).div (hp (k+1)) h

end RationalGerm
end OSR.RubiExtension.Toolkit
