module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.SignedWeight
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Chapter01.Section01_02_02_07.SymbolicPartialFractions

@[expose] public section

/-! # The centered symbolic-binomial route

A fractional power is split only on a justified chart. The integer
quartic denominator itself never contributes a principal-power phase.
-/
namespace OSR.RubiExtension.QuarticQuotients

open OSR.Toolkit Polynomial OSR.RubiExtension.Trinomials.SharedFactor
open scoped BigOperators

noncomputable section

/-- Real centered Appell primitives with a positive intercept. At a zero
pole the relevant Appell term has no second cut. -/
theorem real_symbolic_split_terminal {ι : Type*} {s : Finset ι} {ρ : ι → ℝ} {d e q x : ℝ}
    (hd : 0 < d) (hρ : Set.Pairwise ↑s fun i j => ρ i ≠ ρ j) (hreg : ∀ i ∈ s, x^2 ≠ ρ i)
    (hD : (-e/d)*x^2 < 1)
    (hcut : ∀ i ∈ s, ρ i ≠ 0 → (ρ i)⁻¹ * x^2 < 1) (n : ι → ℕ) (N : Polynomial ℝ) :
    ∃ F : ℝ → ℝ, HasDerivAt F ((linear d e (x^2))^q * (N.eval (x^2) / ∏ i ∈ s, (x^2-ρ i)^n i)) x := by
  let b := -e/d
  have hlin : d*(1-b*x^2) = linear d e (x^2) := by dsimp [b,linear]; field_simp; ring
  have hscale : (linear d e (x^2))^q = d^q * (1-b*x^2)^q := by
    rw [← hlin, Real.mul_rpow hd.le (sub_pos.2 hD).le]
  refine symbolic_split_weight hρ hreg n N ?_ ?_
  · intro z hz
    let A := released_even_terminal_real (p := q) (q := 0) (d := 0) z hz (Or.inl hD)
      (Or.inl (by simp))
    exact ⟨_, (A.const_mul (d^q)).congr_deriv (by rw [hscale]; simp only [zero_mul, sub_zero, Real.rpow_zero, mul_one]; ring)⟩
  · intro i hi hr l
    let A := released_even_terminal_real (p := q) (q := -((l+1 : ℕ) : ℝ)) (d := (ρ i)⁻¹)
      0 (Or.inr le_rfl) (Or.inl hD) (Or.inl (hcut i hi hr))
    refine ⟨_, (A.const_mul (d^q)).congr_deriv ?_⟩
    rw [Real.rpow_neg (sub_pos.2 (hcut i hi hr)).le, Real.rpow_natCast, hscale]
    simp only [Int.cast_zero, mul_zero, zpow_zero, one_mul, div_eq_mul_inv]
    dsimp only [b]
    simp only [div_eq_mul_inv, mul_assoc]

/-- Complex centered primitives. The written argument-sum guard ensures
that the product of principal powers uses the actual source sheet. -/
theorem complex_symbolic_split_terminal {ι : Type*} {s : Finset ι} {ρ : ι → ℂ} {d e q x : ℂ}
    (hd : d ≠ 0) (hρ : Set.Pairwise ↑s fun i j => ρ i ≠ ρ j) (hreg : ∀ i ∈ s, x^2 ≠ ρ i)
    (hD : 1-(-e/d)*x^2 ∈ Complex.slitPlane)
    (hphase : d.arg + (1-(-e/d)*x^2).arg ∈ Set.Ioc (-Real.pi) Real.pi)
    (hcut : ∀ i ∈ s, ρ i ≠ 0 → 1-(ρ i)⁻¹*x^2 ∈ Complex.slitPlane) (n : ι → ℕ) (N : Polynomial ℂ) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((linear d e (x^2))^q * (N.eval (x^2) / ∏ i ∈ s, (x^2-ρ i)^n i)) x := by
  let b := -e/d
  have hlin : d*(1-b*x^2) = linear d e (x^2) := by dsimp [b,linear]; field_simp; ring
  have hscale : (linear d e (x^2))^q = d^q * (1-b*x^2)^q := by rw [← hlin, Complex.mul_cpow hphase]
  refine symbolic_split_weight hρ hreg n N ?_ ?_
  · intro z hz
    let A := released_even_terminal_complex (p := q) (q := 0) (d := 0) z hz (Or.inl hD)
      (Or.inl (by simp [Complex.mem_slitPlane_iff]))
    exact ⟨_, (A.const_mul (d^q)).congr_deriv (by rw [hscale]; simp only [zero_mul, sub_zero, Complex.cpow_zero, mul_one]; ring)⟩
  · intro i hi hr l
    let A := released_even_terminal_complex (p := q) (q := -((l+1 : ℕ) : ℂ)) (d := (ρ i)⁻¹)
      0 (Or.inr le_rfl) (Or.inl hD) (Or.inl (hcut i hi hr))
    refine ⟨_, (A.const_mul (d^q)).congr_deriv ?_⟩
    rw [Complex.cpow_neg, Complex.cpow_natCast, hscale]
    simp only [Int.cast_zero, mul_zero, zpow_zero, one_mul, div_eq_mul_inv]
    dsimp only [b]
    simp only [div_eq_mul_inv, mul_assoc]

end
end OSR.RubiExtension.QuarticQuotients
