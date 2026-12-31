module

public import OSR.RubiExtension.Toolkit.LegendreReal
public import OSR.RubiExtension.Toolkit.RationalGerm
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Toolkit.LegendreSplitHermite
import OSR.RubiExtension.Toolkit.RealChartTerminal

@[expose] public section

/-! # Completing the real cubic reduction in a Legendre chart -/
namespace OSR.RubiExtension.Toolkit

open OSR.Heads Polynomial
open scoped BigOperators

/-- Given the normalized chart, every rational differential with split
finite poles reduces to a regular rational boundary times its sheet and
ordinary real elliptic heads. Zero residues do not evaluate a Pi head. -/
theorem real_legendre_rational_terminal {ι : Type*} {s : Finset ι} {ρ : ι → ℝ}
    {Y : ℝ → ℝ} {k x : ℝ} (h0 : 0 < x) (h1 : x < 1) (hk : 0 < 1-k*x) (hk₀ : k ≠ 0)
    (hk₁ : k ≠ 1)
    (hs : Y x^2 = x*(1-x)*(1-k*x))
    (hy : HasDerivAt Y ((1-2*(1+k)*x+3*k*x^2)/(2*Y x)) x)
    (hρ : Set.InjOn ρ ↑s) (hx : ∀ i ∈ s, x ≠ ρ i) (n : ι → ℕ) (N : Polynomial ℝ) :
    ∃ (B : ℝ → ℝ) (a b : ℝ) (r : ι → ℝ), RationalGerm x B ∧
      (∀ i ∈ s, r i ≠ 0 → ρ i*(1-ρ i)*(1-k*ρ i) ≠ 0) ∧
      let C₀ := realLegendreRoot k x/Y x
      HasDerivAt (fun t => B t*Y t + C₀*(2*a*realEllipticF (realAmplitude t) k +
        (2*b/k)*(realEllipticF (realAmplitude t) k - realEllipticE (realAmplitude t) k) +
        ∑ i ∈ s, if r i = 0 then 0 else (-2*r i/ρ i)*realEllipticPi (ρ i)⁻¹ (realAmplitude t) k))
        (N.eval x / (∏ i ∈ s, (x-ρ i)^n i) / Y x) x := by
  have hY : Y x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2:ℕ) ≠ 0)] at hs
    exact (mul_pos (mul_pos h0 (sub_pos.mpr h1)) hk).ne' hs.symm
  obtain ⟨B,a,b,r,hBr,hr,hB⟩ := legendre_split_hermite hk₀ hk₁ hY hs hy hρ hx n N
  refine ⟨B,a,b,r,hBr,hr,?_⟩
  let C₀ := realLegendreRoot k x/Y x
  have he : 1^2 * Y x^2 = (1:ℝ)*x*(1-x)*(1-k*x) := by simpa using hs
  have trans {F : ℝ → ℝ} {H : ℝ} (hF : HasDerivAt F (H / realLegendreRoot k x) x) :
      HasDerivAt (fun t => C₀ * F t) (H/Y x) x := by
    simpa [C₀] using (real_chart_terminal h0 h1 hk (by norm_num) he (hasDerivAt_id x) hF).2
  have hF := real_legendre_first h0 h1 hk
  have hE := real_legendre_second h0 h1 hk hk₀
  have h₁ := (trans (show HasDerivAt _ (1 / realLegendreRoot k x) x by simpa only [one_div] using hF)).const_mul a
  have h₂ := (trans hE).const_mul b
  have hπ (i : ι) (hi : i ∈ s) :
      HasDerivAt (fun t => C₀ * (if r i = 0 then 0 else
        (-2*r i/ρ i)*realEllipticPi (ρ i)⁻¹ (realAmplitude t) k)) (r i/(x-ρ i)/Y x) x := by
    by_cases hri : r i = 0
    · simpa [hri] using hasDerivAt_const x (0:ℝ)
    · have h := real_legendre_third h0 h1 hk (left_ne_zero_of_mul (left_ne_zero_of_mul (hr i hi hri))) (hx i hi)
      have h' := trans (H := r i/(x-ρ i))
        ((h.const_mul (r i)).congr_deriv (by simp only [div_eq_mul_inv,mul_inv]; ring))
      convert h' using 1
      funext t
      simp only [ite_eq_right hri]
      ring
  have hsum := HasDerivAt.fun_sum (u := s) hπ
  convert (hB.fun_add ((h₁.fun_add h₂).fun_add hsum)) using 1
  · funext t
    simp only [mul_add, Finset.mul_sum]
    ring
  · rw [← Finset.sum_div]
    ring

end OSR.RubiExtension.Toolkit
