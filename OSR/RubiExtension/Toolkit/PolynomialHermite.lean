module

public import OSR.RubiExtension.Toolkit.CubicHermite
public import OSR.RubiExtension.Toolkit.RationalGerm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Polynomial Hermite reduction to two elliptic differentials -/
namespace OSR.RubiExtension.Toolkit

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- Induction on the monomial degree packages successive applications of
  the triangular cubic recurrence. The residual is affine. -/
theorem hermite_reduce_monomial_rational_uniform {q₀ q₁ q₂ q₃ : K}
    (h3 : q₃ ≠ 0) (n : ℕ) :
    ∃ (B : K → K) (a b : K), ∀ x : K, RationalGerm x B ∧ ∀ {Y : K → K}, Y x ≠ 0 →
      Y x ^ 2 = q₀+q₁*x+q₂*x^2+q₃*x^3 →
      HasDerivAt Y ((q₁+2*q₂*x+3*q₃*x^2)/(2*Y x)) x →
      HasDerivAt (fun t => B t * Y t) ((x^n-(a+b*x))/Y x) x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · exact ⟨fun _ => 0, 1, 0, fun x => ⟨RationalGerm.constant 0, fun {_} _ _ _ => by simpa using hasDerivAt_const x (0 : K)⟩⟩
    rcases n with _ | n
    · exact ⟨fun _ => 0, 0, 1, fun x => ⟨RationalGerm.constant 0, fun {_} _ _ _ => by simpa using hasDerivAt_const x (0 : K)⟩⟩
    have he : (n+1)+1 = n+2 := by omega
    rw [he] at ih ⊢
    obtain ⟨B₀, a₀, b₀, hB₀⟩ := ih (n-1) (by omega)
    obtain ⟨B₁, a₁, b₁, hB₁⟩ := ih n (by omega)
    obtain ⟨B₂, a₂, b₂, hB₂⟩ := ih (n+1) (by omega)
    let l : K := q₃*((n : K)+3/2)
    let c₀ : K := q₀*n
    let c₁ : K := q₁*((n : K)+1/2)
    let c₂ : K := q₂*((n : K)+1)
    have hl : l ≠ 0 := by
      refine mul_ne_zero h3 fun hz => ?_
      have hn : ((2*n+3 : ℕ) : K) = 0 := by push_cast; linear_combination 2*hz
      exact (by omega : 2*n+3 ≠ 0) (Nat.cast_eq_zero.mp hn)
    refine ⟨fun t => (t^n - (c₀*B₀ t+c₁*B₁ t+c₂*B₂ t))/l,
      -(c₀*a₀+c₁*a₁+c₂*a₂)/l, -(c₀*b₀+c₁*b₁+c₂*b₂)/l, ?_⟩
    intro x
    obtain ⟨hR₀,h₀⟩ := hB₀ x
    obtain ⟨hR₁,h₁⟩ := hB₁ x
    obtain ⟨hR₂,h₂⟩ := hB₂ x
    refine ⟨?_, ?_⟩
    · exact ((RationalGerm.pow n).sub (((hR₀.const_mul c₀).add
        (hR₁.const_mul c₁)).add (hR₂.const_mul c₂))).div_const l
    · intro Y hY hs hy
      have h := hermite_cubic_monomial n hY hs hy
      change HasDerivAt (fun t => t^n * Y t)
        ((c₀*x^(n-1)+c₁*x^n+c₂*x^(n+1)+l*x^(n+2))/Y x) x at h
      convert (h.fun_sub ((((h₀ hY hs hy).const_mul c₀).fun_add ((h₁ hY hs hy).const_mul c₁)).fun_add
        ((h₂ hY hs hy).const_mul c₂))).div_const l using 1
      · funext; simp only [div_eq_mul_inv]; ring
      · field_simp [hl, hY]; ring

/-- Specialize the algebraic reduction to the given regular point. -/
theorem hermite_reduce_monomial_rational {Y : K → K} {x q₀ q₁ q₂ q₃ : K}
    (h3 : q₃ ≠ 0) (hY : Y x ≠ 0) (hs : Y x ^ 2 = q₀+q₁*x+q₂*x^2+q₃*x^3)
    (hy : HasDerivAt Y ((q₁+2*q₂*x+3*q₃*x^2)/(2*Y x)) x) (n : ℕ) :
    ∃ (B : K → K) (a b : K), RationalGerm x B ∧ HasDerivAt (fun t => B t * Y t) ((x^n-(a+b*x))/Y x) x := by
  obtain ⟨B,a,b,h⟩ := hermite_reduce_monomial_rational_uniform h3 n
  exact ⟨B,a,b,(h x).1,(h x).2 hY hs hy⟩

/-- After all polynomial orders above one are removed, the two remaining
coefficients multiply the first-kind and degree-one Legendre kernels. -/
theorem hermite_reduce_polynomial_rational_uniform {q₀ q₁ q₂ q₃ : K}
    (h3 : q₃ ≠ 0) (P : Polynomial K) :
    ∃ (B : K → K) (a b : K), ∀ x : K, RationalGerm x B ∧ ∀ {Y : K → K}, Y x ≠ 0 →
      Y x ^ 2 = q₀+q₁*x+q₂*x^2+q₃*x^3 →
      HasDerivAt Y ((q₁+2*q₂*x+3*q₃*x^2)/(2*Y x)) x →
      HasDerivAt (fun t => B t * Y t) ((P.eval x-(a+b*x))/Y x) x := by
  induction P using Polynomial.induction_on' with
  | monomial n c =>
    obtain ⟨B, a, b, hB⟩ := hermite_reduce_monomial_rational_uniform h3 n
    refine ⟨fun t => c * B t, c*a, c*b, ?_⟩
    intro x
    obtain ⟨hR,h⟩ := hB x
    refine ⟨hR.const_mul c, ?_⟩
    intro Y hY hs hy
    convert (h hY hs hy).const_mul c using 1
    · funext; ring
    · rw [Polynomial.eval_monomial]; field_simp [hY]
  | add P Q ihP ihQ =>
    obtain ⟨B₀, a₀, b₀, hB₀⟩ := ihP
    obtain ⟨B₁, a₁, b₁, hB₁⟩ := ihQ
    refine ⟨fun t => B₀ t+B₁ t, a₀+a₁, b₀+b₁, ?_⟩
    intro x
    obtain ⟨hR₀,h₀⟩ := hB₀ x
    obtain ⟨hR₁,h₁⟩ := hB₁ x
    refine ⟨hR₀.add hR₁, ?_⟩
    intro Y hY hs hy
    convert (h₀ hY hs hy).fun_add (h₁ hY hs hy) using 1
    · funext; ring
    · rw [Polynomial.eval_add]; field_simp [hY]; ring

/-- Specialize the algebraic reduction to the given regular point. -/
theorem hermite_reduce_polynomial_rational {Y : K → K} {x q₀ q₁ q₂ q₃ : K}
    (h3 : q₃ ≠ 0) (hY : Y x ≠ 0) (hs : Y x ^ 2 = q₀+q₁*x+q₂*x^2+q₃*x^3)
    (hy : HasDerivAt Y ((q₁+2*q₂*x+3*q₃*x^2)/(2*Y x)) x) (P : Polynomial K) :
    ∃ (B : K → K) (a b : K), RationalGerm x B ∧ HasDerivAt (fun t => B t * Y t) ((P.eval x-(a+b*x))/Y x) x := by
  obtain ⟨B,a,b,h⟩ := hermite_reduce_polynomial_rational_uniform h3 P
  exact ⟨B,a,b,(h x).1,(h x).2 hY hs hy⟩

/-- The monomial recurrence with its algebraic boundary left implicit. -/
theorem hermite_reduce_monomial {Y : K → K} {x q₀ q₁ q₂ q₃ : K}
    (h3 : q₃ ≠ 0) (hY : Y x ≠ 0) (hs : Y x ^ 2 = q₀+q₁*x+q₂*x^2+q₃*x^3)
    (hy : HasDerivAt Y ((q₁+2*q₂*x+3*q₃*x^2)/(2*Y x)) x) (n : ℕ) :
    ∃ (B : K → K) (a b : K), HasDerivAt (fun t => B t * Y t) ((x^n-(a+b*x))/Y x) x := by
  obtain ⟨B,a,b,_,h⟩ := hermite_reduce_monomial_rational h3 hY hs hy n
  exact ⟨B,a,b,h⟩

/-- The polynomial recurrence with its algebraic boundary left implicit. -/
theorem hermite_reduce_polynomial {Y : K → K} {x q₀ q₁ q₂ q₃ : K}
    (h3 : q₃ ≠ 0) (hY : Y x ≠ 0) (hs : Y x ^ 2 = q₀+q₁*x+q₂*x^2+q₃*x^3)
    (hy : HasDerivAt Y ((q₁+2*q₂*x+3*q₃*x^2)/(2*Y x)) x) (P : Polynomial K) :
    ∃ (B : K → K) (a b : K), HasDerivAt (fun t => B t * Y t) ((P.eval x-(a+b*x))/Y x) x := by
  obtain ⟨B,a,b,_,h⟩ := hermite_reduce_polynomial_rational h3 hY hs hy P
  exact ⟨B,a,b,h⟩

end OSR.RubiExtension.Toolkit
