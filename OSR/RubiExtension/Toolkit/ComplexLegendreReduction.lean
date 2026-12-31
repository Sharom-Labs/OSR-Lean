module

public import OSR.RubiExtension.Toolkit.LegendreComplex
public import OSR.RubiExtension.Toolkit.RationalGerm
import Mathlib.Tactic.TypeStar
import OSR.RubiExtension.Toolkit.LegendreSplitHermite
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! # Completing a fixed complex Legendre chart -/
namespace OSR.RubiExtension.Toolkit

open OSR.Heads OSR.FractionalPower OSR.Toolkit Polynomial
open scoped BigOperators

/-- The amplitude's root is based at `x`, so `x` itself need not lie in the
principal square-root slit plane. This does not change the curve coordinate
or the locations of any poles. -/
theorem complex_legendre_local_root {x : ℂ} (hx : x ≠ 0) :
    let w (t : ℂ) := ComplexFunctions.sqrt x * ComplexFunctions.sqrt (t/x)
    w x ^ 2 = x ∧ w x ≠ 0 ∧ HasDerivAt w (1/(2*w x)) x := by
  let w (t : ℂ) := ComplexFunctions.sqrt x * ComplexFunctions.sqrt (t/x)
  have hw' : w x = ComplexFunctions.sqrt x := by
    simp [w, hx, complex_sqrt_one]
  have hw : w x ^ 2 = x := by rw [hw', OSR.SymbolicDerivative.FnC.sqrt_sq]
  have hwn : w x ≠ 0 := fun h => hx (by simpa [h] using hw.symm)
  refine ⟨hw,hwn,?_⟩
  have hsl : x/x ∈ Complex.slitPlane := by
    rw [div_self hx]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  have hlin : HasStrictDerivAt (fun t : ℂ => t/x) x⁻¹ x := by
    simpa [div_eq_mul_inv,mul_comm] using (hasStrictDerivAt_id x).const_mul x⁻¹
  refine ((OSR.SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp hlin hsl).hasDerivAt.const_mul
    (ComplexFunctions.sqrt x)).congr_deriv ?_
  rw [div_self hx, complex_sqrt_one]
  change ComplexFunctions.sqrt x * (x⁻¹ / (2 * (1 : ℂ))) = 1 / (2*w x)
  rw [← hw']
  field_simp [hx,hwn]
  linear_combination hw

/-- Rational boundary and elliptic residual for a fixed normalized complex
chart. The branch poles need no Pi cut condition. The theorem does not
claim that a joint chart exists for every choice of evaluation point. -/
theorem complex_legendre_rational_terminal {ι : Type*} {s : Finset ι} {ρ : ι → ℂ}
    {Y : ℂ → ℂ} {k x : ℂ} (h0 : x ≠ 0) (h1 : 1-x ∈ Complex.slitPlane)
    (hk : 1-k*x ∈ Complex.slitPlane) (hk₀ : k ≠ 0) (hk₁ : k ≠ 1)
    (hs : Y x^2 = x*(1-x)*(1-k*x))
    (hy : HasDerivAt Y ((1-2*(1+k)*x+3*k*x^2)/(2*Y x)) x)
    (hρ : Set.InjOn ρ ↑s) (hx : ∀ i ∈ s, x ≠ ρ i)
    (hp : ∀ i ∈ s, ρ i*(1-ρ i)*(1-k*ρ i) ≠ 0 → 1-(ρ i)⁻¹*x ∈ Complex.slitPlane)
    (n : ι → ℕ) (N : Polynomial ℂ) :
    ∃ (B : ℂ → ℂ) (a b : ℂ) (r : ι → ℂ), RationalGerm x B ∧
      (∀ i ∈ s, r i ≠ 0 → ρ i*(1-ρ i)*(1-k*ρ i) ≠ 0) ∧
      let w (t : ℂ) := ComplexFunctions.sqrt x * ComplexFunctions.sqrt (t/x)
      let C₀ := complexLegendreRoot w k x/Y x
      HasDerivAt (fun t => B t*Y t + C₀*(2*a*complexEllipticF (complexAmplitude w t) k +
        (2*b/k)*(complexEllipticF (complexAmplitude w t) k - complexEllipticE (complexAmplitude w t) k) +
        ∑ i ∈ s, if r i = 0 then 0 else (-2*r i/ρ i)*complexEllipticPi (ρ i)⁻¹ (complexAmplitude w t) k))
        (N.eval x / (∏ i ∈ s, (x-ρ i)^n i) / Y x) x := by
  let w (t : ℂ) := ComplexFunctions.sqrt x * ComplexFunctions.sqrt (t/x)
  obtain ⟨hw,hwn,hd⟩ := complex_legendre_local_root h0
  have hY := pow_ne_zero_iff two_ne_zero |>.mp (hs ▸
    mul_ne_zero (mul_ne_zero h0 (Complex.slitPlane_ne_zero h1)) (Complex.slitPlane_ne_zero hk))
  obtain ⟨B,a,b,r,hBr,hr,hB⟩ := legendre_split_hermite hk₀ hk₁ hY hs hy hρ hx n N
  refine ⟨B,a,b,r,hBr,hr,?_⟩
  let C₀ := complexLegendreRoot w k x/Y x
  have hR : complexLegendreRoot w k x ≠ 0 := by
    have hSq : complexLegendreRoot w k x ^ 2 = x*(1-x)*(1-k*x) := by
      dsimp only [complexLegendreRoot]
      rw [mul_pow,mul_pow,hw,OSR.SymbolicDerivative.FnC.sqrt_sq,OSR.SymbolicDerivative.FnC.sqrt_sq]
    exact pow_ne_zero_iff two_ne_zero |>.mp (hSq ▸
      mul_ne_zero (mul_ne_zero h0 (Complex.slitPlane_ne_zero h1)) (Complex.slitPlane_ne_zero hk))
  have trans {F : ℂ → ℂ} {H : ℂ} (hF : HasDerivAt F (H / complexLegendreRoot w k x) x) :
      HasDerivAt (fun t => C₀ * F t) (H/Y x) x := by
    refine (hF.const_mul C₀).congr_deriv ?_
    change (complexLegendreRoot w k x / Y x) * (H / complexLegendreRoot w k x) = H / Y x
    generalize he : complexLegendreRoot w k x = R at hR ⊢
    field_simp [hY,hR]
  have hF := complex_legendre_first (w := w) (u := x) hw hwn h1 hk hd
  have hE := complex_legendre_second (w := w) (u := x) hw hwn h1 hk hk₀ hd
  classical
  have h₁ := (trans (show HasDerivAt _ (1 / complexLegendreRoot w k x) x by simpa only [one_div] using hF)).const_mul a
  have h₂ := (trans hE).const_mul b
  have hπ (i : ι) (hi : i ∈ s) :
      HasDerivAt (fun t => C₀ * (if r i = 0 then 0 else
        (-2*r i/ρ i)*complexEllipticPi (ρ i)⁻¹ (complexAmplitude w t) k)) (r i/(x-ρ i)/Y x) x := by
    by_cases hri : r i = 0
    · simpa [hri] using hasDerivAt_const x (0:ℂ)
    · have he := hr i hi hri
      have h := complex_legendre_third (w := w) (u := x) hw hwn h1 hk (left_ne_zero_of_mul (left_ne_zero_of_mul he))
        (hp i hi he) hd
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
