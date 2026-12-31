module

public import OSR.RubiExtension.Toolkit.CubicHermite
public import OSR.RubiExtension.Toolkit.RationalGerm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Iterating the finite-pole recurrence

The induction removes one order each time, with no test on other poles or
on the degree of the numerator. The part left after the induction is a
polynomial at a branch factor and a simple pole at a nonbranch factor.
-/
namespace OSR.RubiExtension.Toolkit

open Polynomial

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- The branch-pole terms reduce to an algebraic boundary and a polynomial
coefficient. The quadratic branch factor, if present, is never split. -/
theorem hermite_remove_branch_orders_rational_uniform {G S : Polynomial K}
    (hG : G.Monic) (hP : Squarefree (G*S))
    (n : ℕ) (N : Polynomial K) :
    ∃ (A : K → K) (R : Polynomial K),
      ∀ {x : K}, G.eval x ≠ 0 → RationalGerm x A ∧ ∀ {Y : K → K}, Y x ≠ 0 → Y x ^ 2 = (G*S).eval x →
        HasDerivAt Y ((G*S).derivative.eval x / (2*Y x)) x →
        HasDerivAt (fun t => A t * Y t) (N.eval x/G.eval x^n/Y x - R.eval x/Y x) x := by
  induction n generalizing N with
  | zero =>
    refine ⟨fun _ => 0, N, ?_⟩
    intro x hg
    refine ⟨RationalGerm.constant 0, ?_⟩
    intro Y hy hs hdy
    simpa using hasDerivAt_const x (0 : K)
  | succ n ih =>
    obtain ⟨H,W,-,hW⟩ := hermite_branch_certificate (N := N) n hG hP
    let V := W-S*H.derivative - Polynomial.C (2:K)⁻¹*S.derivative*H
    obtain ⟨B,R,hBR⟩ := ih V
    refine ⟨fun t => H.eval t / G.eval t ^ (n+1) + B t, R, ?_⟩
    intro x hg
    obtain ⟨hBr,hB⟩ := hBR hg
    refine ⟨(RationalGerm.poleTerm H G hg (n+1)).add hBr, ?_⟩
    intro Y hy hs hdy
    have hV : V.eval x = W.eval x-S.eval x*H.derivative.eval x-S.derivative.eval x*H.eval x/2 := by
      simp [V, div_eq_mul_inv]; ring
    have hstep := hermite_branch_step n hg hy hs hdy hW
    convert hstep.fun_add (hB hy hs hdy) using 1
    · funext; ring
    · rw [hV]; ring

/-- Specialize the algebraic reduction to a regular point on the sheet. -/
theorem hermite_remove_branch_orders_rational {Y : K → K} {G S : Polynomial K} {x : K}
    (hG : G.Monic) (hP : Squarefree (G*S))
    (hg : G.eval x ≠ 0) (hy : Y x ≠ 0) (hs : Y x ^ 2 = (G*S).eval x)
    (hdy : HasDerivAt Y ((G*S).derivative.eval x / (2*Y x)) x) (n : ℕ) (N : Polynomial K) :
    ∃ (A : K → K) (R : Polynomial K),
      RationalGerm x A ∧ HasDerivAt (fun t => A t * Y t) (N.eval x/G.eval x^n/Y x - R.eval x/Y x) x := by
  obtain ⟨A,R,h⟩ := hermite_remove_branch_orders_rational_uniform hG hP n N
  exact ⟨A,R,(h hg).1,(h hg).2 hy hs hdy⟩

/-- The nonbranch recurrence stops at a simple pole; any polynomial part of
that last coefficient can be separated by ordinary polynomial division. -/
theorem hermite_remove_nonbranch_orders_rational_uniform {P G : Polynomial K}
    (hG : G.Monic) (hSq : Squarefree G) (hP : IsCoprime P G)
    (n : ℕ) (N : Polynomial K) :
    ∃ (A : K → K) (R : Polynomial K),
      ∀ {x : K}, G.eval x ≠ 0 → RationalGerm x A ∧ ∀ {Y : K → K}, Y x ≠ 0 → Y x ^ 2 = P.eval x →
        HasDerivAt Y (P.derivative.eval x / (2*Y x)) x →
        HasDerivAt (fun t => A t * Y t) (N.eval x/G.eval x^(n+1)/Y x - R.eval x/G.eval x/Y x) x := by
  induction n generalizing N with
  | zero =>
    refine ⟨fun _ => 0, N, ?_⟩
    intro x hg
    refine ⟨RationalGerm.constant 0, ?_⟩
    intro Y hy hs hdy
    simpa using hasDerivAt_const x (0 : K)
  | succ n ih =>
    obtain ⟨H,W,-,hW⟩ := hermite_nonbranch_certificate (N := N) (n+1) (Nat.succ_ne_zero n) hG hSq hP
    let V := W-P*H.derivative - Polynomial.C (2:K)⁻¹*P.derivative*H
    obtain ⟨B,R,hBR⟩ := ih V
    refine ⟨fun t => H.eval t / G.eval t ^ (n+1) + B t, R, ?_⟩
    intro x hg
    obtain ⟨hBr,hB⟩ := hBR hg
    refine ⟨(RationalGerm.poleTerm H G hg (n+1)).add hBr, ?_⟩
    intro Y hy hs hdy
    have hV : V.eval x = W.eval x-P.eval x*H.derivative.eval x-P.derivative.eval x*H.eval x/2 := by
      simp [V, div_eq_mul_inv]; ring
    have hstep := hermite_nonbranch_step (n+1) hg hy hs hdy hW
    convert hstep.fun_add (hB hy hs hdy) using 1
    · funext; ring
    · rw [hV]; ring

/-- Specialize the algebraic reduction to a regular point on the sheet. -/
theorem hermite_remove_nonbranch_orders_rational {Y : K → K} {P G : Polynomial K} {x : K}
    (hG : G.Monic) (hSq : Squarefree G) (hP : IsCoprime P G)
    (hg : G.eval x ≠ 0) (hy : Y x ≠ 0) (hs : Y x ^ 2 = P.eval x)
    (hdy : HasDerivAt Y (P.derivative.eval x / (2*Y x)) x) (n : ℕ) (N : Polynomial K) :
    ∃ (A : K → K) (R : Polynomial K),
      RationalGerm x A ∧ HasDerivAt (fun t => A t * Y t) (N.eval x/G.eval x^(n+1)/Y x - R.eval x/G.eval x/Y x) x := by
  obtain ⟨A,R,h⟩ := hermite_remove_nonbranch_orders_rational_uniform hG hSq hP n N
  exact ⟨A,R,(h hg).1,(h hg).2 hy hs hdy⟩

/-- The branch recurrence with its algebraic boundary left implicit. -/
theorem hermite_remove_branch_orders {Y : K → K} {G S : Polynomial K} {x : K}
    (hG : G.Monic) (hP : Squarefree (G*S))
    (hg : G.eval x ≠ 0) (hy : Y x ≠ 0) (hs : Y x ^ 2 = (G*S).eval x)
    (hdy : HasDerivAt Y ((G*S).derivative.eval x / (2*Y x)) x) (n : ℕ) (N : Polynomial K) :
    ∃ (A : K → K) (R : Polynomial K),
      HasDerivAt (fun t => A t * Y t) (N.eval x/G.eval x^n/Y x - R.eval x/Y x) x := by
  obtain ⟨A,R,_,h⟩ := hermite_remove_branch_orders_rational hG hP hg hy hs hdy n N
  exact ⟨A,R,h⟩

/-- The nonbranch recurrence with its algebraic boundary left implicit. -/
theorem hermite_remove_nonbranch_orders {Y : K → K} {P G : Polynomial K} {x : K}
    (hG : G.Monic) (hSq : Squarefree G) (hP : IsCoprime P G)
    (hg : G.eval x ≠ 0) (hy : Y x ≠ 0) (hs : Y x ^ 2 = P.eval x)
    (hdy : HasDerivAt Y (P.derivative.eval x / (2*Y x)) x) (n : ℕ) (N : Polynomial K) :
    ∃ (A : K → K) (R : Polynomial K),
      HasDerivAt (fun t => A t * Y t) (N.eval x/G.eval x^(n+1)/Y x - R.eval x/G.eval x/Y x) x := by
  obtain ⟨A,R,_,h⟩ := hermite_remove_nonbranch_orders_rational hG hSq hP hg hy hs hdy n N
  exact ⟨A,R,h⟩

/-- A real monic quadratic of negative discriminant can be submitted whole
as a branch factor of the squarefree cubic. Its local denominator test is
a consequence of the discriminant, not a separate condition. -/
theorem hermite_real_quadratic_branch {Y : ℝ → ℝ} {b c x : ℝ} {S : Polynomial ℝ}
    (hd : b^2 < 4*c) (n : ℕ) (N : Polynomial ℝ) :
    let G : Polynomial ℝ := X^2 + C b*X + C c
    Squarefree (G*S) → Y x ≠ 0 → Y x ^ 2 = (G*S).eval x →
    HasDerivAt Y ((G*S).derivative.eval x / (2*Y x)) x →
    ∃ (A : ℝ → ℝ) (R : Polynomial ℝ),
      HasDerivAt (fun t => A t * Y t) (N.eval x/G.eval x^n/Y x - R.eval x/Y x) x := by
  dsimp only
  intro hP hy hs hdy
  have hg : (X^2 + C b*X + C c : Polynomial ℝ).Monic := by
    have hlinear : (C b*X : Polynomial ℝ).degree ≤ 1 := by
      simpa using (degree_mul_le_of_le (a := 0) (b := 1) (degree_C_le (a := b)) (by simp : (X : Polynomial ℝ).degree ≤ 1))
    have hdeg : (C b*X+C c : Polynomial ℝ).degree < (2 : WithBot ℕ) :=
      lt_of_le_of_lt (degree_add_le _ _) (max_lt (hlinear.trans_lt (by decide)) (degree_C_le.trans_lt (by decide)))
    simpa [add_assoc] using (monic_X_pow_add (n := 2) (p := C b*X+C c) hdeg)
  have h₀ : (X^2 + C b*X + C c : Polynomial ℝ).eval x ≠ 0 := by
    simp only [eval_add,eval_pow,eval_X,eval_mul,eval_C]
    exact (show 0 < x^2+b*x+c by nlinarith [sq_nonneg (2*x+b)]).ne'
  exact hermite_remove_branch_orders hg hP h₀ hy hs hdy n N

/-- In the reciprocal quartic chart the old point at infinity is `u=0`.
If the cubic is nonzero there, remove only higher orders of `X` and split
its final numerator by ordinary polynomial division. The term `c/(u Y)`
is passed to the third-kind terminal, even though `u=0` is not a branch. -/
theorem hermite_reciprocal_zero_pole {Y : K → K} {P : Polynomial K} {u : K}
    (hP : P.eval 0 ≠ 0) (hu : u ≠ 0) (hy : Y u ≠ 0) (hs : Y u ^ 2 = P.eval u)
    (hdy : HasDerivAt Y (P.derivative.eval u / (2*Y u)) u) (n : ℕ) (N : Polynomial K) :
    ∃ (A : K → K) (R : Polynomial K) (c : K),
      HasDerivAt (fun t => A t * Y t)
        (N.eval u/u^(n+1)/Y u - (R.eval u/Y u + c/(u*Y u))) u := by
  have hcop : IsCoprime P Polynomial.X := by
    refine ⟨Polynomial.C (P.eval 0)⁻¹, -(Polynomial.C (P.eval 0)⁻¹ * (P /ₘ Polynomial.X)), ?_⟩
    have he := Polynomial.modByMonic_add_div P Polynomial.X
    rw [Polynomial.modByMonic_X] at he
    have hsplit : P - Polynomial.X * (P /ₘ Polynomial.X) = Polynomial.C (P.eval 0) :=
      sub_eq_iff_eq_add.mpr he.symm
    calc
      _ = Polynomial.C (P.eval 0)⁻¹ * (P - Polynomial.X * (P /ₘ Polynomial.X)) := by ring
      _ = 1 := by
        rw [hsplit, ← Polynomial.C_mul, inv_mul_cancel₀ hP, Polynomial.C_1]
  have hX : Squarefree (Polynomial.X : Polynomial K) := Polynomial.separable_X.squarefree
  obtain ⟨A, S, hA⟩ := hermite_remove_nonbranch_orders Polynomial.monic_X hX hcop
    (by simpa using hu) hy hs hdy n N
  have he := Polynomial.modByMonic_add_div S Polynomial.X
  rw [Polynomial.modByMonic_X] at he
  have hev := congrArg (Polynomial.eval u) he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
  refine ⟨A, S /ₘ Polynomial.X, S.eval 0, ?_⟩
  refine hA.congr_deriv ?_
  simp only [Polynomial.eval_X]
  rw [← hev]
  field_simp [hu, hy]
  ring

omit [CharZero K] in
/-- With no higher pole to remove, the remaining simple-pole coefficient is
exactly the numerator at zero. In particular `N = 1` leaves coefficient 1. -/
theorem hermite_reciprocal_simple_residue {Y : K → K} {N : Polynomial K} {u : K}
    (hu : u ≠ 0) (hy : Y u ≠ 0) :
    N.eval u / u / Y u = (N /ₘ Polynomial.X).eval u / Y u + N.eval 0 / (u*Y u) := by
  have he := Polynomial.modByMonic_add_div N Polynomial.X
  rw [Polynomial.modByMonic_X] at he
  have hev := congrArg (Polynomial.eval u) he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
  rw [← hev]
  field_simp [hu,hy]
  ring

end OSR.RubiExtension.Toolkit
