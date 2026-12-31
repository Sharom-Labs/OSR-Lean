module

public import OSR.Heads.EllipticPi
public import OSR.Heads.EllipticE
import OSR.Toolkit.EllipticPiComplex
import OSR.FractionalPower.InverseFunctions
import OSR.SymbolicDerivative.ComplexInverseFunctions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Terminal complex Legendre differentials

The square root in the amplitude may be a signed local root. The other two
radicands and the third-kind denominator still obey their principal cuts.
-/
namespace OSR.RubiExtension.Toolkit

open OSR OSR.Heads OSR.FractionalPower OSR.Toolkit
open scoped BigOperators

noncomputable abbrev complexAmplitude (w : ℂ → ℂ) (t : ℂ) := ComplexFunctions.arcsin (w t)
noncomputable abbrev complexLegendreRoot (w : ℂ → ℂ) (m t : ℂ) :=
  w t * ComplexFunctions.sqrt (1-t) * ComplexFunctions.sqrt (1-m*t)

private theorem complexAmplitude_laws {w : ℂ → ℂ} {u : ℂ}
    (hw : w u ^ 2 = u) (hu : 1-u ∈ Complex.slitPlane)
    (hd : HasDerivAt w (1/(2*w u)) u) :
    Complex.sin (complexAmplitude w u)^2 = u ∧ |(complexAmplitude w u).re| < Real.pi/2 ∧
    HasDerivAt (complexAmplitude w) ((ComplexFunctions.sqrt (1-u))⁻¹ * (1/(2*w u))) u := by
  have h : 1-w u ^ 2 ∈ Complex.slitPlane := by rwa [hw]
  have hs : Complex.sin (ComplexFunctions.arcsin (w u)) = w u :=
    InverseFunctionValueLaws.complex.sin_arcsin _ h
  refine ⟨by rw [complexAmplitude, hs, hw], abs_arcsin_re_lt_pi_div_two h, ?_⟩
  have ha := (InverseFunctionDerivativeLaws.complex.arcsin _ h (Complex.slitPlane_ne_zero h)).comp u hd
  change HasDerivAt (complexAmplitude w)
    ((ComplexFunctions.sqrt (1-w u ^ 2))⁻¹ * (1/(2*w u))) u at ha
  rwa [hw] at ha

private theorem complex_root_ne_zero {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt t ≠ 0 := by
  intro h
  exact Complex.slitPlane_ne_zero ht (by rw [← SymbolicDerivative.FnC.sqrt_sq t, h, zero_pow two_ne_zero])

/-- First kind with the chosen analytic square root of the chart variable. -/
theorem complex_legendre_first {w : ℂ → ℂ} {m u : ℂ} (hw : w u ^ 2 = u)
    (hw₀ : w u ≠ 0) (hu : 1-u ∈ Complex.slitPlane) (hm : 1-m*u ∈ Complex.slitPlane)
    (hd : HasDerivAt w (1/(2*w u)) u) :
    HasDerivAt (fun t => 2 * complexEllipticF (complexAmplitude w t) m)
      (complexLegendreRoot w m u)⁻¹ u := by
  obtain ⟨hsin, hφ, ha⟩ := complexAmplitude_laws hw hu hd
  have hF : ComplexEllipticFDomain (complexAmplitude w u) m := ⟨by rwa [hsin], fun _ => hφ⟩
  refine (((hasDerivAt_complexEllipticF hF).comp u ha).const_mul 2).congr_deriv ?_
  rw [hsin]
  dsimp [complexLegendreRoot]
  field_simp [hw₀, complex_root_ne_zero hu, complex_root_ne_zero hm]

/-- Linear polynomial remainder over the complex chart. -/
theorem complex_legendre_second {w : ℂ → ℂ} {m u : ℂ} (hw : w u ^ 2 = u)
    (hw₀ : w u ≠ 0) (hu : 1-u ∈ Complex.slitPlane) (hm : 1-m*u ∈ Complex.slitPlane)
    (hm₀ : m ≠ 0) (hd : HasDerivAt w (1/(2*w u)) u) :
    HasDerivAt (fun t => (2/m)*(complexEllipticF (complexAmplitude w t) m -
      complexEllipticE (complexAmplitude w t) m)) (u / complexLegendreRoot w m u) u := by
  obtain ⟨hsin, hφ, ha⟩ := complexAmplitude_laws hw hu hd
  have hF : ComplexEllipticFDomain (complexAmplitude w u) m := ⟨by rwa [hsin], fun _ => hφ⟩
  have hE : ComplexEllipticEDomain (complexAmplitude w u) m := hF.1
  refine ((((hasDerivAt_complexEllipticF hF).comp u ha).fun_sub
    ((hasDerivAt_complexEllipticE hE).comp u ha)).const_mul (2/m)).congr_deriv ?_
  rw [hsin]
  dsimp [complexLegendreRoot]
  field_simp [hm₀, hw₀, complex_root_ne_zero hu, complex_root_ne_zero hm]
  rw [SymbolicDerivative.FnC.sqrt_sq]
  ring

/-- Third kind; the pole test is the complex head's actual slit condition,
not merely that the evaluation point differs from the pole. -/
theorem complex_legendre_third {w : ℂ → ℂ} {m u z : ℂ} (hw : w u ^ 2 = u)
    (hw₀ : w u ≠ 0) (hu : 1-u ∈ Complex.slitPlane) (hm : 1-m*u ∈ Complex.slitPlane)
    (hz : z ≠ 0) (hp : 1-z⁻¹*u ∈ Complex.slitPlane) (hd : HasDerivAt w (1/(2*w u)) u) :
    HasDerivAt (fun t => (-2/z)*complexEllipticPi z⁻¹ (complexAmplitude w t) m)
      (((u-z)*complexLegendreRoot w m u)⁻¹) u := by
  obtain ⟨hsin, hφ, ha⟩ := complexAmplitude_laws hw hu hd
  have hπ : ComplexEllipticPiDomain z⁻¹ (complexAmplitude w u) m :=
    ⟨by rwa [hsin], by rwa [hsin], fun _ => hφ⟩
  have he : 1-z⁻¹*u = (z-u)/z := by field_simp [hz]
  have hzu : z-u ≠ 0 := by
    intro heq
    exact Complex.slitPlane_ne_zero hp (by simp [he, heq])
  have huz : u-z ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hzu).symm
  refine (((hasDerivAt_complexEllipticPi hπ).comp u ha).const_mul (-2/z)).congr_deriv ?_
  rw [hsin, he]
  dsimp [complexLegendreRoot]
  field_simp [hz, hzu, huz, hw₀, complex_root_ne_zero hu, complex_root_ne_zero hm]
  ring

/-- The signed amplitude uses `w` itself as the independent variable. At
`w = 0` the inverse sine and all three kernels remain regular; there is
no derivative of a square root of the chart variable there. -/
private theorem complex_signed_amplitude {w : ℂ} (h : 1-w^2 ∈ Complex.slitPlane) :
    Complex.sin (ComplexFunctions.arcsin w)^2 = w^2 ∧
      |(ComplexFunctions.arcsin w).re| < Real.pi/2 ∧
      HasDerivAt ComplexFunctions.arcsin (ComplexFunctions.sqrt (1-w^2))⁻¹ w := by
  refine ⟨?_,abs_arcsin_re_lt_pi_div_two h,?_⟩
  · have hs : Complex.sin (ComplexFunctions.arcsin w) = w :=
      InverseFunctionValueLaws.complex.sin_arcsin _ h
    rw [hs]

  · exact InverseFunctionDerivativeLaws.complex.arcsin _ h (Complex.slitPlane_ne_zero h)

/-- First kind after the signed square pullback, including the branch
endpoint. This stays in the fixed chart `u=w²`. -/
theorem complex_legendre_signed_first {m w : ℂ} (h : 1-w^2 ∈ Complex.slitPlane)
    (hm : 1-m*w^2 ∈ Complex.slitPlane) :
    HasDerivAt (fun z => complexEllipticF (ComplexFunctions.arcsin z) m)
      (ComplexFunctions.sqrt (1-w^2)*ComplexFunctions.sqrt (1-m*w^2))⁻¹ w := by
  obtain ⟨hs,hφ,ha⟩ := complex_signed_amplitude h
  have hF : ComplexEllipticFDomain (ComplexFunctions.arcsin w) m := ⟨by rwa [hs], fun _ => hφ⟩
  refine ((hasDerivAt_complexEllipticF hF).comp w ha).congr_deriv ?_
  rw [hs, mul_inv]
  ring

/-- Linear remainder after the signed square pullback. -/
theorem complex_legendre_signed_second {m w : ℂ} (h : 1-w^2 ∈ Complex.slitPlane)
    (hm : 1-m*w^2 ∈ Complex.slitPlane) (hm₀ : m ≠ 0) :
    HasDerivAt (fun z => (complexEllipticF (ComplexFunctions.arcsin z) m -
      complexEllipticE (ComplexFunctions.arcsin z) m)/m)
      (w^2/(ComplexFunctions.sqrt (1-w^2)*ComplexFunctions.sqrt (1-m*w^2))) w := by
  obtain ⟨hs,hφ,ha⟩ := complex_signed_amplitude h
  have hF : ComplexEllipticFDomain (ComplexFunctions.arcsin w) m := ⟨by rwa [hs], fun _ => hφ⟩
  have hE : ComplexEllipticEDomain (ComplexFunctions.arcsin w) m := hF.1
  refine ((((hasDerivAt_complexEllipticF hF).fun_sub
    (hasDerivAt_complexEllipticE hE)).comp w ha).div_const m).congr_deriv ?_
  rw [hs]
  field_simp [hm₀, complex_root_ne_zero h, complex_root_ne_zero hm]
  rw [SymbolicDerivative.FnC.sqrt_sq]
  ring

/-- Nonbranch simple pole after the signed square pullback. -/
theorem complex_legendre_signed_third {m w z : ℂ} (h : 1-w^2 ∈ Complex.slitPlane)
    (hm : 1-m*w^2 ∈ Complex.slitPlane) (hz : z ≠ 0) (hp : 1-z⁻¹*w^2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => (-1/z)*complexEllipticPi z⁻¹ (ComplexFunctions.arcsin v) m)
      (((w^2-z)*(ComplexFunctions.sqrt (1-w^2)*ComplexFunctions.sqrt (1-m*w^2)))⁻¹) w := by
  obtain ⟨hs,hφ,ha⟩ := complex_signed_amplitude h
  have hπ : ComplexEllipticPiDomain z⁻¹ (ComplexFunctions.arcsin w) m :=
    ⟨by rwa [hs], by rwa [hs], fun _ => hφ⟩
  have he : 1-z⁻¹*w^2 = (z-w^2)/z := by field_simp [hz]
  have hzu : z-w^2 ≠ 0 := by
    intro heq
    exact Complex.slitPlane_ne_zero hp (by simp [he,heq])
  have huz : w^2-z ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hzu).symm
  refine (((hasDerivAt_complexEllipticPi hπ).comp w ha).const_mul (-1/z)).congr_deriv ?_
  rw [hs,he]
  field_simp [hz,hzu,huz,complex_root_ne_zero h,complex_root_ne_zero hm]
  ring

/-- Join the constant, linear, and simple-pole residuals on the signed
square chart, including at zero. A zero coefficient imposes no cut test
and contributes no elliptic head. -/
theorem complex_legendre_signed_residual {ι : Type*} (s : Finset ι) (ρ r : ι → ℂ)
    {a b m w : ℂ} (h : 1-w^2 ∈ Complex.slitPlane) (hm : 1-m*w^2 ∈ Complex.slitPlane)
    (hm₀ : m ≠ 0) (hp : ∀ i ∈ s, r i ≠ 0 → ρ i ≠ 0 ∧ 1-(ρ i)⁻¹*w^2 ∈ Complex.slitPlane) :
    HasDerivAt (fun z => a*complexEllipticF (ComplexFunctions.arcsin z) m +
      b*((complexEllipticF (ComplexFunctions.arcsin z) m -
        complexEllipticE (ComplexFunctions.arcsin z) m)/m) +
      ∑ i ∈ s, if r i = 0 then 0 else
        (-r i/ρ i)*complexEllipticPi (ρ i)⁻¹ (ComplexFunctions.arcsin z) m)
      ((a+b*w^2+∑ i ∈ s, r i/(w^2-ρ i))/
        (ComplexFunctions.sqrt (1-w^2)*ComplexFunctions.sqrt (1-m*w^2))) w := by
  let Y := ComplexFunctions.sqrt (1-w^2)*ComplexFunctions.sqrt (1-m*w^2)
  have hpi (i : ι) (hi : i ∈ s) : HasDerivAt (fun z => if r i = 0 then 0 else
      (-r i/ρ i)*complexEllipticPi (ρ i)⁻¹ (ComplexFunctions.arcsin z) m)
      (r i/(w^2-ρ i)/Y) w := by
    by_cases hr : r i = 0
    · simpa [hr] using hasDerivAt_const w (0:ℂ)
    · obtain ⟨hz,hcut⟩ := hp i hi hr
      have hh := (complex_legendre_signed_third h hm hz hcut).const_mul (r i)
      convert hh using 1
      · funext z
        simp only [ite_eq_right hr]
        ring
      · simp only [Y, div_eq_mul_inv, mul_inv]
        ring
  refine (((complex_legendre_signed_first h hm).const_mul a).fun_add
    ((complex_legendre_signed_second h hm hm₀).const_mul b) |>.fun_add
    (HasDerivAt.fun_sum (u := s) hpi)).congr_deriv ?_
  change a*Y⁻¹+b*(w^2/Y)+∑ i ∈ s, r i/(w^2-ρ i)/Y = _
  rw [← Finset.sum_div]
  simp only [Y, div_eq_mul_inv]
  ring

end OSR.RubiExtension.Toolkit
