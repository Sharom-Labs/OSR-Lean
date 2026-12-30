module

public import OSR.RubiExtension.Toolkit.LegendreReal
public import OSR.RubiExtension.Toolkit.ComplexAffineRootRatios
import OSR.FractionalPower.InverseFunctions
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.EllipticPiComplex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Domains of the written first-kind amplitude -/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.Heads OSR.FractionalPower OSR.Toolkit

private theorem normalizedAmplitudeSquares {K : Type} [Field K] {α β γ x ℓ Y : K}
    (hL : γ-α ≠ 0) (hC : 1+γ*x^2 ≠ 0) (hl : ℓ^2 = γ-α) (hY : Y^2 = 1+γ*x^2) :
    let w := ℓ*x/Y
    let k := (γ-β)/(γ-α)
    1-w^2 = (1+α*x^2)/(1+γ*x^2) ∧ 1-k*w^2 = (1+β*x^2)/(1+γ*x^2) := by
  dsimp only
  rw [div_pow, mul_pow, hl, hY]
  constructor <;> field_simp [hL,hC] <;> ring

theorem real_three_radical_domains {α β γ x : ℝ} (hαγ : α < γ)
    (hA : 0 < 1+α*x^2) (hB : 0 < 1+β*x^2) (hC : 0 < 1+γ*x^2) :
    let w := Real.sqrt (γ-α)*x / Real.sqrt (1+γ*x^2)
    let k := (γ-β)/(γ-α)
    (-1 < w ∧ w < 1 ∧ RealEllipticDomain (Real.arcsin w) k) := by
  let w := Real.sqrt (γ-α)*x / Real.sqrt (1+γ*x^2)
  let k := (γ-β)/(γ-α)
  obtain ⟨h₁,h₂⟩ := normalizedAmplitudeSquares (sub_pos.mpr hαγ).ne' hC.ne'
    (Real.sq_sqrt (sub_nonneg.mpr hαγ.le)) (Real.sq_sqrt hC.le) (β := β)
  have hw : -1 < w ∧ w < 1 := by
    have hp := div_pos hA hC
    change 1-w^2 = _ at h₁
    rw [← h₁] at hp
    constructor <;> nlinarith
  refine ⟨hw.1, hw.2, realEllipticDomain_of_abs_le (Real.neg_pi_div_two_lt_arcsin.mpr hw.1).le
    (Real.arcsin_lt_pi_div_two.mpr hw.2).le ?_⟩
  rw [Real.sin_arcsin hw.1.le hw.2.le, h₂]
  exact div_pos hB hC

theorem complex_three_radical_domains {α β γ : ℝ} {x : ℂ} (hαγ : α < γ)
    (hA : 1+(α : ℂ)*x^2 ∈ Complex.slitPlane) (hB : 1+(β : ℂ)*x^2 ∈ Complex.slitPlane)
    (hC : 1+(γ : ℂ)*x^2 ∈ Complex.slitPlane) :
    let w := ComplexFunctions.sqrt ((γ : ℂ)-α)*x / ComplexFunctions.sqrt (1+(γ : ℂ)*x^2)
    let k := ((γ : ℂ)-β)/((γ : ℂ)-α)
    1-w^2 ∈ Complex.slitPlane ∧ ComplexEllipticFDomain (ComplexFunctions.arcsin w) k := by
  have hL : (γ : ℂ)-(α : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hαγ.ne')
  obtain ⟨h₁,h₂⟩ := normalizedAmplitudeSquares hL (Complex.slitPlane_ne_zero hC)
    (SymbolicDerivative.FnC.sqrt_sq _) (SymbolicDerivative.FnC.sqrt_sq _) (β := (β : ℂ))
  let w := ComplexFunctions.sqrt ((γ : ℂ)-α)*x / ComplexFunctions.sqrt (1+(γ : ℂ)*x^2)
  have hcut : 1-w^2 ∈ Complex.slitPlane := h₁ ▸ complex_affine_ratio_slit hA hC
  have hsin : Complex.sin (ComplexFunctions.arcsin w) = w := InverseFunctionValueLaws.complex.sin_arcsin w hcut
  refine ⟨hcut, ?_, fun _ => abs_arcsin_re_lt_pi_div_two hcut⟩
  rw [hsin, h₂]
  exact complex_affine_ratio_slit hB hC

end OSR.RubiExtension.Toolkit
