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

end OSR.RubiExtension.Toolkit
