module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import OSR.RubiExtension.Chapter01.Section01_02_02_03.SharedFactorTerminal
import OSR.RubiExtension.Toolkit.CubicHermiteReduction
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Separate a rational weight before applying a symbolic binomial terminal -/
namespace OSR.RubiExtension.QuarticQuotients

open Polynomial OSR.RubiExtension.Toolkit
open scoped BigOperators

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

noncomputable section

omit [CharZero K] in
private theorem coeff_of_lt_linear {p : Polynomial K} {r : K} (h : p.degree < (X - C r).degree) :
    p = C (p.coeff 0) := by
  by_cases hp : p = 0
  · simp [hp]
  · apply eq_C_of_natDegree_le_zero
    have hn : p.natDegree < 1 := (natDegree_lt_iff_degree_lt hp).mpr (by simpa using h)
    omega

/-- Combine terminal functions only after exact partial fractions. Positive
powers of the original variable become polynomial moments, and an origin
pole is folded into the signed even order instead of an Appell argument. -/
theorem symbolic_split_weight {ι : Type*} {s : Finset ι} {ρ : ι → K} {x W : K}
    (hρ : Set.Pairwise ↑s fun i j => ρ i ≠ ρ j) (hreg : ∀ i ∈ s, x^2 ≠ ρ i)
    (n : ι → ℕ) (N : Polynomial K)
    (monomial : ∀ z : ℤ, (x ≠ 0 ∨ 0 ≤ z) → ∃ F : K → K, HasDerivAt F (W * x^(2*z : ℤ)) x)
    (pole : ∀ i ∈ s, ρ i ≠ 0 → ∀ l : ℕ, ∃ F : K → K,
      HasDerivAt F (W / (1 - (ρ i)⁻¹*x^2)^(l+1)) x) :
    ∃ F : K → K, HasDerivAt F (W * (N.eval (x^2) / ∏ i ∈ s, (x^2-ρ i)^n i)) x := by
  classical
  let G (i : ι) : Polynomial K := X - C (ρ i)
  obtain ⟨Q,R,hR,hval⟩ := evaluated_partial_fractions (G := G) (x := x^2)
    (fun i _ => monic_X_sub_C (ρ i))
    (fun i hi j hj hij => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (hρ hi hj hij)).isUnit)
    (fun i hi => by simpa only [G, eval_sub, eval_X, eval_C] using sub_ne_zero.2 (hreg i hi)) n N
  simp only [G, eval_sub, eval_X, eval_C] at hval
  have hpoly (i : ℕ) : ∃ F : K → K, HasDerivAt F (W * (Q.coeff i * (x^2)^i)) x := by
    obtain ⟨F,h⟩ := monomial i (Or.inr (Int.natCast_nonneg i))
    refine ⟨fun v => Q.coeff i * F v, (h.const_mul _).congr_deriv ?_⟩
    rw [show (2 : ℤ) * i = ((2*i : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, pow_mul]
    ring
  have hterm (i : ι) (l : Fin (n i)) : ∃ F : K → K, i ∈ s →
      HasDerivAt F (W * ((R i l).eval (x^2) / (x^2-ρ i)^(l.val+1))) x := by
    by_cases hi : i ∈ s
    · rw [coeff_of_lt_linear (hR i hi l), eval_C]
      by_cases hr : ρ i = 0
      · have hx : x ≠ 0 := by intro h; exact hreg i hi (by simp [h, hr])
        obtain ⟨F,h⟩ := monomial (-((l.val+1 : ℕ) : ℤ)) (Or.inl hx)
        refine ⟨fun v => ((R i l).coeff 0)*F v, fun _ => (h.const_mul _).congr_deriv ?_⟩
        rw [hr, sub_zero, show 2 * (-((l.val+1 : ℕ) : ℤ)) = -((2 * (l.val+1) : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_mul]
        ring
      · obtain ⟨F,h⟩ := pole i hi hr l.val
        refine ⟨fun v => (((R i l).coeff 0)/(-ρ i)^(l.val+1))*F v, fun _ => (h.const_mul _).congr_deriv ?_⟩
        have hfac : x^2 - ρ i = (-ρ i)*(1 - (ρ i)⁻¹*x^2) := by field_simp; ring
        rw [hfac, mul_pow]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
    · exact ⟨0,fun h => (hi h).elim⟩
  choose F₀ hF₀ using hpoly
  choose F hF using hterm
  have h₀ := HasDerivAt.fun_sum (u := Finset.range (Q.natDegree+1)) (fun i _ => hF₀ i)
  have h₁ := HasDerivAt.fun_sum (u := s) (fun i hi => HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hF i l hi))
  refine ⟨fun v => (∑ i ∈ Finset.range (Q.natDegree+1), F₀ i v) + ∑ i ∈ s, ∑ l, F i l v,
    (h₀.fun_add h₁).congr_deriv ?_⟩
  rw [hval, mul_add, eval_eq_sum_range]
  simp only [Finset.mul_sum]

end
end OSR.RubiExtension.QuarticQuotients
