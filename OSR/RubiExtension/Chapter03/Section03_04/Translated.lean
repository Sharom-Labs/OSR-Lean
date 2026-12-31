module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.LogAffineAtZero
import OSR.RubiExtension.Chapter03.Section03_04.CircularQuadraticPair
import OSR.RubiExtension.Chapter03.Section03_04.ExteriorQuadraticComplex
import OSR.RubiExtension.Chapter03.Section03_04.FirstOrderResonance
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogConjugate
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogDoubleRoot
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogParts
import OSR.RubiExtension.Chapter03.Section03_04.RationalReciprocalSplit

@[expose] public section

/-! # Agreement with the translated Rubi bodies, results, and residuals

The pattern variables `u,v` are written as `d*f,d*g`, using alignment of
coefficients. A written integral monomial order is represented by an integer.
The selectors determine the applicable instances of these local identities. -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

theorem rubiExtension03_04Homogeneous_translated_real
    (a b c d g p r x : ℝ) (j : ℤ) (hg : g ≠ 0) (hx : x ≠ 0)
    (hh : (j : ℝ)+1+2*r ≠ 0) (hQ : PowerExtension.real.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.real.powDefined (d * (quadratic 0 g x)) p)
    (hW : 0 < logArgument PowerExtension.real c d 0 g p x)
    : HasDerivAt (fun t => ((((t ^ (j+1)) * (PowerExtension.real.pow ((g : ℝ) * (t ^ (2 : ℕ))) r)) * ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (g : ℝ)) * (t ^ (2 : ℕ))) p))))) + ((-1 : ℝ) * ((((2 : ℝ) * b) * p) * (((((j : ℝ) + (0)) + (1 : ℝ)) + ((2 : ℝ) * r)))⁻¹)))) * (((((j : ℝ) + (0)) + (1 : ℝ)) + ((2 : ℝ) * r)))⁻¹))
      (((x ^ j) * (PowerExtension.real.pow ((g : ℝ) * (x ^ (2 : ℕ))) r)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (g : ℝ)) * (x ^ (2 : ℕ))) p)))))) x := by
  have align (t : ℝ) : (d*g)*t^2 = d*(g*t^2) := by ring
  have h := rubiExtension03_04Homogeneous_holds_real a b c d g p r x j hg hx hh hQ hD hW
  convert h using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04Homogeneous_translated_complex
    (a b c d g p r x : ℂ) (j : ℤ) (hg : g ≠ 0) (hx : x ≠ 0)
    (hh : (j : ℂ)+1+2*r ≠ 0) (hQ : PowerExtension.complex.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.complex.powDefined (d * (quadratic 0 g x)) p)
    (hW : logArgument PowerExtension.complex c d 0 g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => ((((t ^ (j+1)) * (PowerExtension.complex.pow ((g : ℂ) * (t ^ (2 : ℕ))) r)) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (g : ℂ)) * (t ^ (2 : ℕ))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * (((((j : ℂ) + (0)) + (1 : ℂ)) + ((2 : ℂ) * r)))⁻¹)))) * (((((j : ℂ) + (0)) + (1 : ℂ)) + ((2 : ℂ) * r)))⁻¹))
      (((x ^ j) * (PowerExtension.complex.pow ((g : ℂ) * (x ^ (2 : ℕ))) r)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (g : ℂ)) * (x ^ (2 : ℕ))) p)))))) x := by
  have align (t : ℂ) : (d*g)*t^2 = d*(g*t^2) := by ring
  have h := rubiExtension03_04Homogeneous_holds_complex a b c d g p r x j hg hx hh hQ hD hW
  convert h using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04HomogeneousLogSquare_translated_real
    (a b c d g p r x : ℝ) (j : ℤ) (hβ : b*p ≠ 0)
    (hh : (j : ℝ)+1+2*r = 0) (hQ : PowerExtension.real.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.real.powDefined (d * (quadratic 0 g x)) p)
    (hW : 0 < logArgument PowerExtension.real c d 0 g p x)
    : HasDerivAt (fun t => ((((t ^ (j+1)) * (PowerExtension.real.pow ((g : ℝ) * (t ^ (2 : ℕ))) r)) * ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (g : ℝ)) * (t ^ (2 : ℕ))) p))))) ^ (2 : ℕ))) * ((((4 : ℝ) * b) * p))⁻¹))
      (((x ^ j) * (PowerExtension.real.pow ((g : ℝ) * (x ^ (2 : ℕ))) r)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (g : ℝ)) * (x ^ (2 : ℕ))) p)))))) x := by
  have align (t : ℝ) : (d*g)*t^2 = d*(g*t^2) := by ring
  have h := homogeneous_log_square_holds_real a b c d g p r x j hh hβ hQ hD hW
  convert h using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04HomogeneousLogSquare_translated_complex
    (a b c d g p r x : ℂ) (j : ℤ) (hβ : b*p ≠ 0)
    (hh : (j : ℂ)+1+2*r = 0) (hQ : PowerExtension.complex.powDefined (quadratic 0 g x) r)
    (hD : PowerExtension.complex.powDefined (d * (quadratic 0 g x)) p)
    (hW : logArgument PowerExtension.complex c d 0 g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => ((((t ^ (j+1)) * (PowerExtension.complex.pow ((g : ℂ) * (t ^ (2 : ℕ))) r)) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (g : ℂ)) * (t ^ (2 : ℕ))) p))))) ^ (2 : ℕ))) * ((((4 : ℂ) * b) * p))⁻¹))
      (((x ^ j) * (PowerExtension.complex.pow ((g : ℂ) * (x ^ (2 : ℕ))) r)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (g : ℂ)) * (x ^ (2 : ℕ))) p)))))) x := by
  have align (t : ℂ) : (d*g)*t^2 = d*(g*t^2) := by ring
  have h := homogeneous_log_square_holds_complex a b c d g p r x j hh hβ hQ hD hW
  convert h using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04LowerXOrder_translated_real
    (a b c d f g p r x : ℝ) (j : ℤ) (hj : 1 ≤ j) (hh : ((j : ℝ)+2*(r+1))*g ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (I1 I2 : ℝ → ℝ)
    (hI1 : HasDerivAt I1 (((x ^ (j-1)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ (j+1)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) x)
    : HasDerivAt (fun t => ((((((t ^ j) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) (r + (1 : ℝ)))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p)))))) + ((-1 : ℝ) * (((((j : ℝ) + (1)) + ((-1 : ℝ) * (1 : ℝ))) * (f : ℝ)) * (I1 t)))) + ((-1 : ℝ) * (((((2 : ℝ) * b) * p) * (g : ℝ)) * (I2 t)))) * (((g : ℝ) * ((((j : ℝ) + (1)) + ((2 : ℝ) * r)) + (1 : ℝ))))⁻¹))
      (((x ^ (j+1)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04LowerXOrder_holds_real a b c d f g p r x j hj hh hQ hD hW I1 I2
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h2 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04LowerXOrder_translated_complex
    (a b c d f g p r x : ℂ) (j : ℤ) (hj : 1 ≤ j) (hh : ((j : ℂ)+2*(r+1))*g ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (I1 I2 : ℂ → ℂ)
    (hI1 : HasDerivAt I1 (((x ^ (j-1)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ (j+1)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) x)
    : HasDerivAt (fun t => ((((((t ^ j) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) (r + (1 : ℂ)))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p)))))) + ((-1 : ℂ) * (((((j : ℂ) + (1)) + ((-1 : ℂ) * (1 : ℂ))) * (f : ℂ)) * (I1 t)))) + ((-1 : ℂ) * (((((2 : ℂ) * b) * p) * (g : ℂ)) * (I2 t)))) * (((g : ℂ) * ((((j : ℂ) + (1)) + ((2 : ℂ) * r)) + (1 : ℂ))))⁻¹))
      (((x ^ (j+1)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04LowerXOrder_holds_complex a b c d f g p r x j hj hh hQ hD hW I1 I2
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h2 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04RaiseXOrder_translated_real
    (a b c d f g p r x : ℝ) (j : ℤ) (hj : j ≤ -1) (hx : x ≠ 0) (hh : (j : ℝ)*f ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (I1 I2 : ℝ → ℝ)
    (hI1 : HasDerivAt I1 (((x ^ (j+1)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ (j+1)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) x)
    : HasDerivAt (fun t => ((((((t ^ j) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) (r + (1 : ℝ)))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p)))))) + ((-1 : ℝ) * ((((((j : ℝ) + (-1)) + ((2 : ℝ) * r)) + (3 : ℝ)) * (g : ℝ)) * (I1 t)))) + ((-1 : ℝ) * (((((2 : ℝ) * b) * p) * (g : ℝ)) * (I2 t)))) * (((((j : ℝ) + (-1)) + (1 : ℝ)) * (f : ℝ)))⁻¹))
      (((x ^ (j-1)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04RaiseXOrder_holds_real a b c d f g p r x j hj hx hh hQ hD hW I1 I2
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h2 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04RaiseXOrder_translated_complex
    (a b c d f g p r x : ℂ) (j : ℤ) (hj : j ≤ -1) (hx : x ≠ 0) (hh : (j : ℂ)*f ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (I1 I2 : ℂ → ℂ)
    (hI1 : HasDerivAt I1 (((x ^ (j+1)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ (j+1)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) x)
    : HasDerivAt (fun t => ((((((t ^ j) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) (r + (1 : ℂ)))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p)))))) + ((-1 : ℂ) * ((((((j : ℂ) + (-1)) + ((2 : ℂ) * r)) + (3 : ℂ)) * (g : ℂ)) * (I1 t)))) + ((-1 : ℂ) * (((((2 : ℂ) * b) * p) * (g : ℂ)) * (I2 t)))) * (((((j : ℂ) + (-1)) + (1 : ℂ)) * (f : ℂ)))⁻¹))
      (((x ^ (j-1)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04RaiseXOrder_holds_complex a b c d f g p r x j hj hx hh hQ hD hW I1 I2
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h2 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04FirstXOrder_translated_real
    (a b c d f g p r x : ℝ) (hh : g*(r+1) ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    : HasDerivAt (fun t => (((PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) (r + (1 : ℝ))) * ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℝ) * ((b * p) * ((r + (1 : ℝ)))⁻¹)))) * ((((2 : ℝ) * (g : ℝ)) * (r + (1 : ℝ))))⁻¹))
      ((x * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04FirstXOrder_holds_real a b c d f g p r x hh hQ hD hW
  convert h using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04FirstXOrder_translated_complex
    (a b c d f g p r x : ℂ) (hh : g*(r+1) ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => (((PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) (r + (1 : ℂ))) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((b * p) * ((r + (1 : ℂ)))⁻¹)))) * ((((2 : ℂ) * (g : ℂ)) * (r + (1 : ℂ))))⁻¹))
      ((x * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04FirstXOrder_holds_complex a b c d f g p r x hh hQ hD hW
  convert h using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04LowerQuadraticOrderEvenBase_translated_real
    (a b c d f g p r x : ℝ) (hh : ((0 : ℤ) : ℝ)+1+2*r ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (I1 I2 I3 : ℝ → ℝ)
    (hI1 : HasDerivAt I1 ((PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + ((-1 : ℝ) * (1 : ℝ)))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r) x)
    (hI3 : HasDerivAt I3 (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + ((-1 : ℝ) * (1 : ℝ)))) x)
    : HasDerivAt (fun t => (((((t * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) r)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p)))))) + ((((2 : ℝ) * r) * (f : ℝ)) * (I1 t))) + ((-1 : ℝ) * ((((2 : ℝ) * b) * p) * ((I2 t) + ((-1 : ℝ) * ((f : ℝ) * (I3 t))))))) * (((1 : ℝ) + ((2 : ℝ) * r)))⁻¹))
      ((PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_lower_quadratic_order_holds_real a b c d f g p r x 0 (.inr (by norm_num)) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04LowerQuadraticOrderEvenBase_translated_complex
    (a b c d f g p r x : ℂ) (hh : ((0 : ℤ) : ℂ)+1+2*r ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (I1 I2 I3 : ℂ → ℂ)
    (hI1 : HasDerivAt I1 ((PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + ((-1 : ℂ) * (1 : ℂ)))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r) x)
    (hI3 : HasDerivAt I3 (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + ((-1 : ℂ) * (1 : ℂ)))) x)
    : HasDerivAt (fun t => (((((t * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) r)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p)))))) + ((((2 : ℂ) * r) * (f : ℂ)) * (I1 t))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * ((I2 t) + ((-1 : ℂ) * ((f : ℂ) * (I3 t))))))) * (((1 : ℂ) + ((2 : ℂ) * r)))⁻¹))
      ((PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_lower_quadratic_order_holds_complex a b c d f g p r x 0 (.inr (by norm_num)) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04RaiseQuadraticOrderEvenBase_translated_real
    (a b c d f g p r x : ℝ) (hh : 2*(r+1)*f ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (I1 I2 I3 : ℝ → ℝ)
    (hI1 : HasDerivAt I1 ((PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + (1 : ℝ))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + (1 : ℝ))) x)
    (hI3 : HasDerivAt I3 (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r) x)
    : HasDerivAt (fun t => ((((((1 : ℝ) + ((2 : ℝ) * (r + (1 : ℝ)))) * (I1 t)) + ((-1 : ℝ) * ((t * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) (r + (1 : ℝ)))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p)))))))) + ((((2 : ℝ) * b) * p) * ((I2 t) + ((-1 : ℝ) * ((f : ℝ) * (I3 t)))))) * ((((2 : ℝ) * (r + (1 : ℝ))) * (f : ℝ)))⁻¹))
      ((PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_raise_quadratic_order_holds_real a b c d f g p r x 0 (.inr (by norm_num)) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04RaiseQuadraticOrderEvenBase_translated_complex
    (a b c d f g p r x : ℂ) (hh : 2*(r+1)*f ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (I1 I2 I3 : ℂ → ℂ)
    (hI1 : HasDerivAt I1 ((PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + (1 : ℂ))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + (1 : ℂ))) x)
    (hI3 : HasDerivAt I3 (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r) x)
    : HasDerivAt (fun t => ((((((1 : ℂ) + ((2 : ℂ) * (r + (1 : ℂ)))) * (I1 t)) + ((-1 : ℂ) * ((t * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) (r + (1 : ℂ)))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p)))))))) + ((((2 : ℂ) * b) * p) * ((I2 t) + ((-1 : ℂ) * ((f : ℂ) * (I3 t)))))) * ((((2 : ℂ) * (r + (1 : ℂ))) * (f : ℂ)))⁻¹))
      ((PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_raise_quadratic_order_holds_complex a b c d f g p r x 0 (.inr (by norm_num)) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04LowerQuadraticOrderReciprocalBase_translated_real
    (a b c d f g p r x : ℝ) (hx : x ≠ 0) (hh : (((-1) : ℤ) : ℝ)+1+2*r ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (I1 I2 I3 : ℝ → ℝ)
    (hI1 : HasDerivAt I1 (((x ^ (-1 : ℤ)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + ((-1 : ℝ) * (1 : ℝ))))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ (-1 : ℤ)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) x)
    (hI3 : HasDerivAt I3 ((x ^ (-1 : ℤ)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + ((-1 : ℝ) * (1 : ℝ))))) x)
    : HasDerivAt (fun t => (((((PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) r) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p)))))) + ((((2 : ℝ) * r) * (f : ℝ)) * (I1 t))) + ((-1 : ℝ) * ((((2 : ℝ) * b) * p) * ((I2 t) + ((-1 : ℝ) * ((f : ℝ) * (I3 t))))))) * (((0 : ℝ) + ((2 : ℝ) * r)))⁻¹))
      (((PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) * (x)⁻¹) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_lower_quadratic_order_holds_real a b c d f g p r x (-1) (.inl hx) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04LowerQuadraticOrderReciprocalBase_translated_complex
    (a b c d f g p r x : ℂ) (hx : x ≠ 0) (hh : (((-1) : ℤ) : ℂ)+1+2*r ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (I1 I2 I3 : ℂ → ℂ)
    (hI1 : HasDerivAt I1 (((x ^ (-1 : ℤ)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + ((-1 : ℂ) * (1 : ℂ))))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ (-1 : ℤ)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) x)
    (hI3 : HasDerivAt I3 ((x ^ (-1 : ℤ)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + ((-1 : ℂ) * (1 : ℂ))))) x)
    : HasDerivAt (fun t => (((((PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) r) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p)))))) + ((((2 : ℂ) * r) * (f : ℂ)) * (I1 t))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * ((I2 t) + ((-1 : ℂ) * ((f : ℂ) * (I3 t))))))) * (((0 : ℂ) + ((2 : ℂ) * r)))⁻¹))
      (((PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) * (x)⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_lower_quadratic_order_holds_complex a b c d f g p r x (-1) (.inl hx) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04RaiseQuadraticOrderReciprocalBase_translated_real
    (a b c d f g p r x : ℝ) (hx : x ≠ 0) (hh : 2*(r+1)*f ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (I1 I2 I3 : ℝ → ℝ)
    (hI1 : HasDerivAt I1 (((x ^ (-1 : ℤ)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + (1 : ℝ)))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ (-1 : ℤ)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + (1 : ℝ)))) x)
    (hI3 : HasDerivAt I3 ((x ^ (-1 : ℤ)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) x)
    : HasDerivAt (fun t => ((((((0 : ℝ) + ((2 : ℝ) * (r + (1 : ℝ)))) * (I1 t)) + ((-1 : ℝ) * ((PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) (r + (1 : ℝ))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p)))))))) + ((((2 : ℝ) * b) * p) * ((I2 t) + ((-1 : ℝ) * ((f : ℝ) * (I3 t)))))) * ((((2 : ℝ) * (r + (1 : ℝ))) * (f : ℝ)))⁻¹))
      (((PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) * (x)⁻¹) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_raise_quadratic_order_holds_real a b c d f g p r x (-1) (.inl hx) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04RaiseQuadraticOrderReciprocalBase_translated_complex
    (a b c d f g p r x : ℂ) (hx : x ≠ 0) (hh : 2*(r+1)*f ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (I1 I2 I3 : ℂ → ℂ)
    (hI1 : HasDerivAt I1 (((x ^ (-1 : ℤ)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + (1 : ℂ)))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ (-1 : ℤ)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + (1 : ℂ)))) x)
    (hI3 : HasDerivAt I3 ((x ^ (-1 : ℤ)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) x)
    : HasDerivAt (fun t => ((((((0 : ℂ) + ((2 : ℂ) * (r + (1 : ℂ)))) * (I1 t)) + ((-1 : ℂ) * ((PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) (r + (1 : ℂ))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p)))))))) + ((((2 : ℂ) * b) * p) * ((I2 t) + ((-1 : ℂ) * ((f : ℂ) * (I3 t)))))) * ((((2 : ℂ) * (r + (1 : ℂ))) * (f : ℂ)))⁻¹))
      (((PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) * (x)⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_raise_quadratic_order_holds_complex a b c d f g p r x (-1) (.inl hx) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04ArcsinhBasePositiveQuadratic_translated_real
    (a b c d p x : ℝ) (f g : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hQ : 0 < quadratic (f : ℝ) (g : ℝ) x)
    (hD : PowerExtension.real.powDefined (d * (quadratic (f : ℝ) (g : ℝ) x)) p)
    (hW : 0 < logArgument PowerExtension.real c d (f : ℝ) (g : ℝ) p x)
    : HasDerivAt (fun t => (((((Real.arsinh (((Real.sqrt (g : ℝ)) * t) * ((Real.sqrt (f : ℝ)))⁻¹)) * ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℝ) * ((((2 : ℝ) * b) * p) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((-1 : ℝ) * (Real.exp (((-1 : ℝ) * (2 : ℝ)) * (Real.arsinh (((Real.sqrt (g : ℝ)) * t) * ((Real.sqrt (f : ℝ)))⁻¹)))))))))))) + ((-1 : ℝ) * ((b * p) * ((Real.arsinh (((Real.sqrt (g : ℝ)) * t) * ((Real.sqrt (f : ℝ)))⁻¹)) ^ (2 : ℕ))))) + ((b * p) * (Heads.realPolyLog (2 : ℝ) ((-1 : ℝ) * (Real.exp (((-1 : ℝ) * (2 : ℝ)) * (Real.arsinh (((Real.sqrt (g : ℝ)) * t) * ((Real.sqrt (f : ℝ)))⁻¹)))))))) * ((Real.sqrt (g : ℝ)))⁻¹))
      ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p))))) * ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ))))))⁻¹) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_arcsinh_base_holds_real a b c d f g p x hf hg hD hW
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04ArcsinhBasePositiveQuadratic_translated_complex
    (a b c d p x : ℂ) (f g : ℝ) (hf : 0 < f) (hg : 0 < g)
    (hQ : quadratic (f : ℂ) (g : ℂ) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d * (quadratic (f : ℂ) (g : ℂ) x)) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) (g : ℂ) p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => (((((ComplexFunctions.arcsinh (((ComplexFunctions.sqrt (g : ℂ)) * t) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp (((-1 : ℂ) * (2 : ℂ)) * (ComplexFunctions.arcsinh (((ComplexFunctions.sqrt (g : ℂ)) * t) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)))))))))))) + ((-1 : ℂ) * ((b * p) * ((ComplexFunctions.arcsinh (((ComplexFunctions.sqrt (g : ℂ)) * t) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)) ^ (2 : ℕ))))) + ((b * p) * (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * (Complex.exp (((-1 : ℂ) * (2 : ℂ)) * (ComplexFunctions.arcsinh (((ComplexFunctions.sqrt (g : ℂ)) * t) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)))))))) * ((ComplexFunctions.sqrt (g : ℂ)))⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p))))) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ))))))⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04ArcsinhBasePositiveQuadratic_holds_complex a b c d p x f g hf hg hQ hD hW
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04ArctanhBaseInward_translated_real
    (a b c d p x : ℝ) (f g : ℝ) (hf : 0 < f) (hg : g < 0) (hx : x ≠ 0)
    (hQ : 0 < quadratic (f : ℝ) (g : ℝ) x)
    (hD : PowerExtension.real.powDefined (d * (quadratic (f : ℝ) (g : ℝ) x)) p)
    (hW : 0 < logArgument PowerExtension.real c d (f : ℝ) (g : ℝ) p x)
    : HasDerivAt (fun t => (((((-1 : ℝ) * ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℝ) * ((((2 : ℝ) * b) * p) * (Real.log ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹)))))) * (Real.artanh ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹))) + ((-1 : ℝ) * ((b * p) * (((Heads.realPolyLog (2 : ℝ) ((1 : ℝ) + ((-1 : ℝ) * ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹)))) + ((Real.log ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹)) * (Real.log ((1 : ℝ) + ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹))))) + (Heads.realPolyLog (2 : ℝ) ((-1 : ℝ) * ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹))))))) * ((Real.sqrt (f : ℝ)))⁻¹))
      ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p))))) * ((x * (Real.sqrt ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))))))⁻¹) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_arctanh_base_holds_real a b c d f g p x hf hg.ne hx hQ hD hW
  simp only [ite_eq_right (not_lt_of_gt hg)] at h
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04ArctanhBaseInward_translated_complex
    (a b c d p x : ℂ) (f g : ℝ) (hf : 0 < f) (hg : g < 0) (hx : x ≠ 0)
    (hQ : quadratic (f : ℂ) (g : ℂ) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d * (quadratic (f : ℂ) (g : ℂ) x)) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) (g : ℂ) p x ∈ Complex.slitPlane)
    (hA : FieldInterpretation.complex.fnDefined .arctanh (ComplexFunctions.sqrt (quadratic (f : ℂ) (g : ℂ) x) / ComplexFunctions.sqrt f))
    : HasDerivAt (fun t => (((((-1 : ℂ) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * (Complex.log ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)))))) * (ComplexFunctions.arctanh ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹))) + ((-1 : ℂ) * ((b * p) * (((Heads.complexPolyLog (2 : ℂ) ((1 : ℂ) + ((-1 : ℂ) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)))) + ((Complex.log ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)) * (Complex.log ((1 : ℂ) + ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹))))) + (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹))))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p))))) * ((x * (ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))))))⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_arctanh_base_positive_quadratic_holds_complex a b c d g p x f false hf (Complex.ofReal_ne_zero.2 hg.ne) hx hQ hD hW hA
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04ArctanhBaseOutward_translated_real
    (a b c d p x : ℝ) (f g : ℝ) (hf : 0 < f) (hg : 0 < g) (hx : x ≠ 0)
    (hQ : 0 < quadratic (f : ℝ) (g : ℝ) x)
    (hD : PowerExtension.real.powDefined (d * (quadratic (f : ℝ) (g : ℝ) x)) p)
    (hW : 0 < logArgument PowerExtension.real c d (f : ℝ) (g : ℝ) p x)
    : HasDerivAt (fun t => (((((-1 : ℝ) * ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℝ) * ((((2 : ℝ) * b) * p) * (Real.log ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹)))))) * (Real.artanh ((1 : ℝ) * (((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹))⁻¹))) + ((-1 : ℝ) * ((b * p) * (((Heads.realPolyLog (2 : ℝ) ((1 : ℝ) + ((-1 : ℝ) * ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹)))) + ((Real.log ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹)) * (Real.log ((1 : ℝ) + ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹))))) + (Heads.realPolyLog (2 : ℝ) ((-1 : ℝ) * ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt (f : ℝ)))⁻¹))))))) * ((Real.sqrt (f : ℝ)))⁻¹))
      ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p))))) * ((x * (Real.sqrt ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))))))⁻¹) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_arctanh_base_holds_real a b c d f g p x hf hg.ne' hx hQ hD hW
  simp only [ite_eq_left hg] at h
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04ArctanhBaseOutward_translated_complex
    (a b c d p x : ℂ) (f g : ℝ) (hf : 0 < f) (hg : 0 < g) (hx : x ≠ 0)
    (hQ : quadratic (f : ℂ) (g : ℂ) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d * (quadratic (f : ℂ) (g : ℂ) x)) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) (g : ℂ) p x ∈ Complex.slitPlane)
    (hA : FieldInterpretation.complex.fnDefined .arctanh ((ComplexFunctions.sqrt (quadratic (f : ℂ) (g : ℂ) x) / ComplexFunctions.sqrt f)⁻¹))
    : HasDerivAt (fun t => (((((-1 : ℂ) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * (Complex.log ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)))))) * (ComplexFunctions.arctanh ((1 : ℂ) * (((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹))⁻¹))) + ((-1 : ℂ) * ((b * p) * (((Heads.complexPolyLog (2 : ℂ) ((1 : ℂ) + ((-1 : ℂ) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)))) + ((Complex.log ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹)) * (Complex.log ((1 : ℂ) + ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹))))) + (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹))))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p))))) * ((x * (ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))))))⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_arctanh_base_positive_quadratic_holds_complex a b c d g p x f true hf (Complex.ofReal_ne_zero.2 hg.ne') hx hQ hD hW hA
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04ExteriorArcsinhBase_translated_real
    (a b c d p x : ℝ) (f g : ℝ) (hf : f < 0) (hg : 0 < g)
    (hQ : 0 < quadratic (f : ℝ) (g : ℝ) x)
    (hD : PowerExtension.real.powDefined (d * (quadratic (f : ℝ) (g : ℝ) x)) p)
    (hW : 0 < logArgument PowerExtension.real c d (f : ℝ) (g : ℝ) p x)
    : HasDerivAt (fun t => ((t * ((((Real.arsinh ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt ((-1 : ℝ) * (f : ℝ))))⁻¹)) * ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℝ) * ((((2 : ℝ) * b) * p) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * (Real.exp (((-1 : ℝ) * (2 : ℝ)) * (Real.arsinh ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt ((-1 : ℝ) * (f : ℝ))))⁻¹))))))))))) + ((-1 : ℝ) * ((b * p) * ((Real.arsinh ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt ((-1 : ℝ) * (f : ℝ))))⁻¹)) ^ (2 : ℕ))))) + ((b * p) * (Heads.realPolyLog (2 : ℝ) (Real.exp (((-1 : ℝ) * (2 : ℝ)) * (Real.arsinh ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ))))) * ((Real.sqrt ((-1 : ℝ) * (f : ℝ))))⁻¹)))))))) * ((Real.sqrt ((g : ℝ) * (t ^ (2 : ℕ)))))⁻¹))
      ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p))))) * ((Real.sqrt ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ))))))⁻¹) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_exterior_arcsinh_quadratic_holds_real a b c d f g p x hf hg hQ hD hW
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04ExteriorArcsinhBase_translated_complex
    (a b c d p x : ℂ) (f g : ℝ) (hf : f < 0) (hg : g ≠ 0)
    (hQ : quadratic (f : ℂ) (g : ℂ) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d * (quadratic (f : ℂ) (g : ℂ) x)) p)
    (hW : logArgument PowerExtension.complex c d (f : ℂ) (g : ℂ) p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => ((t * ((((ComplexFunctions.arcsinh ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))⁻¹)) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * (Complex.exp (((-1 : ℂ) * (2 : ℂ)) * (ComplexFunctions.arcsinh ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))⁻¹))))))))))) + ((-1 : ℂ) * ((b * p) * ((ComplexFunctions.arcsinh ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))⁻¹)) ^ (2 : ℕ))))) + ((b * p) * (Heads.complexPolyLog (2 : ℂ) (Complex.exp (((-1 : ℂ) * (2 : ℂ)) * (ComplexFunctions.arcsinh ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))⁻¹)))))))) * ((ComplexFunctions.sqrt ((g : ℂ) * (t ^ (2 : ℕ)))))⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p))))) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ))))))⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_exterior_arcsinh_quadratic_holds_complex a b c d g p x f hf hQ hD hW
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04FirstXOrderPole_translated_real
    (a b c d f g p x : ℝ) (hh : (b*p)*g ≠ 0)
    (hD : PowerExtension.real.powDefined (d * (quadratic f g x)) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    : HasDerivAt (fun t => (((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p))))) ^ (2 : ℕ)) * (((((4 : ℝ) * b) * p) * (g : ℝ)))⁻¹))
      ((x * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) * (((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))))⁻¹) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := first_order_resonance_holds_real a b c d f g p x hh hD hW
  convert h using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04FirstXOrderPole_translated_complex
    (a b c d f g p x : ℂ) (hh : (b*p)*g ≠ 0)
    (hD : PowerExtension.complex.powDefined (d * (quadratic f g x)) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => (((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) ^ (2 : ℕ)) * (((((4 : ℂ) * b) * p) * (g : ℂ)))⁻¹))
      ((x * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) * (((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))))⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := first_order_resonance_holds_complex a b c d f g p x hh hD hW
  convert h using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04RaiseQuadraticOrderAtXResonance_translated_real
    (a b c d f g p r x : ℝ) (j : ℤ) (hj : 1 < j) (hh : 2*(r+1)*f ≠ 0) (hr : (j : ℝ)+1+2*r = 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) r)
    (hD : PowerExtension.real.powDefined (d * quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (I1 I2 I3 : ℝ → ℝ)
    (hI1 : HasDerivAt I1 (((x ^ j) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + (1 : ℝ)))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ j) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) (r + (1 : ℝ)))) x)
    (hI3 : HasDerivAt I3 ((x ^ j) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) x)
    : HasDerivAt (fun t => (((((2 : ℝ) * (I1 t)) + ((-1 : ℝ) * (((t ^ (j+1)) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) (r + (1 : ℝ)))) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (t ^ (2 : ℕ)))) p)))))))) + ((((2 : ℝ) * b) * p) * ((I2 t) + ((-1 : ℝ) * ((f : ℝ) * (I3 t)))))) * ((((2 : ℝ) * (r + (1 : ℝ))) * (f : ℝ)))⁻¹))
      (((x ^ j) * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_raise_quadratic_order_holds_real a b c d f g p r x j (.inr (by omega)) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have he : (j : ℝ)+1+2*(r+1) = 2 := by linarith only [hr]
  rw [he] at h3
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04RaiseQuadraticOrderAtXResonance_translated_complex
    (a b c d f g p r x : ℂ) (j : ℤ) (hj : 1 < j) (hh : 2*(r+1)*f ≠ 0) (hr : (j : ℂ)+1+2*r = 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) r)
    (hD : PowerExtension.complex.powDefined (d * quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (I1 I2 I3 : ℂ → ℂ)
    (hI1 : HasDerivAt I1 (((x ^ j) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + (1 : ℂ)))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x)
    (hI2 : HasDerivAt I2 ((x ^ j) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) (r + (1 : ℂ)))) x)
    (hI3 : HasDerivAt I3 ((x ^ j) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) x)
    : HasDerivAt (fun t => (((((2 : ℂ) * (I1 t)) + ((-1 : ℂ) * (((t ^ (j+1)) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) (r + (1 : ℂ)))) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p)))))))) + ((((2 : ℂ) * b) * p) * ((I2 t) + ((-1 : ℂ) * ((f : ℂ) * (I3 t)))))) * ((((2 : ℂ) * (r + (1 : ℂ))) * (f : ℂ)))⁻¹))
      (((x ^ j) * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) r)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubi_extension_03_04_raise_quadratic_order_holds_complex a b c d f g p r x j (.inr (by omega)) hh hQ hD hW I1 I2 I3
  have h1 := h (by
    convert hI1 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h2 := h1 (by
    convert hI2 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have h3 := h2 (by
    convert hI3 using 1 <;> simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp)
  have he : (j : ℂ)+1+2*(r+1) = 2 := by linear_combination hr
  rw [he] at h3
  convert h3 using 1
  · funext t
    simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [weight, logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04AffinePowerLogParts_translated_real
    (a b c f g p e h x : ℝ) (j : ℤ) (hx : e+h*x ≠ 0 ∨ 0 ≤ j)
    (hh : h*((j : ℝ)+1) ≠ 0)
    (hD : PowerExtension.real.powDefined (quadratic f g x) p) (hW : 0 < logArgument PowerExtension.real c 1 f g p x)
    (I1 : ℝ → ℝ) (hU : HasDerivAt I1 ((((e + (h * x)) ^ (j+1)) * x) * (((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))))⁻¹) x)
    : HasDerivAt (fun t => (((((e + (h * t)) ^ (j+1)) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) p)))))) + ((-1 : ℝ) * (((((2 : ℝ) * b) * p) * (g : ℝ)) * (I1 t)))) * ((h * (((j : ℝ) + (0)) + (1 : ℝ))))⁻¹))
      (((e + (h * x)) ^ j) * (a + (b * (Real.log (c * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) p)))))) x := by
  have h := rubiExtension03_04AffinePowerLogParts_holds_real a b c f g p e h x j hx hh hD hW I1
  have hp := h (by
    convert hU using 1
    simp [quadratic, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04AffinePowerLogParts_translated_complex
    (a b c f g p e h x : ℂ) (j : ℤ) (hx : e+h*x ≠ 0 ∨ 0 ≤ j)
    (hh : h*((j : ℂ)+1) ≠ 0)
    (hD : PowerExtension.complex.powDefined (quadratic f g x) p) (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane)
    (I1 : ℂ → ℂ) (hU : HasDerivAt I1 ((((e + (h * x)) ^ (j+1)) * x) * (((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))))⁻¹) x)
    : HasDerivAt (fun t => (((((e + (h * t)) ^ (j+1)) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) p)))))) + ((-1 : ℂ) * (((((2 : ℂ) * b) * p) * (g : ℂ)) * (I1 t)))) * ((h * (((j : ℂ) + (0)) + (1 : ℂ))))⁻¹))
      (((e + (h * x)) ^ j) * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) p)))))) x := by
  have h := rubiExtension03_04AffinePowerLogParts_holds_complex a b c f g p e h x j hx hh hD hW I1
  have hp := h (by
    convert hU using 1
    simp [quadratic, div_eq_mul_inv] <;> ring_nf <;> simp)
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04SimplePoleRealRoots_translated_real
    (a b c f g p e h x : ℝ) (hg : g ≠ 0) (hh : h ≠ 0) (hr : 0 < -f/g)
    (hsep : quadratic (f : ℝ) (g : ℝ) (-e/h) ≠ 0)
    (ha : e+h*x ≠ 0)
    (hD : PowerExtension.real.powDefined (quadratic (f : ℝ) (g : ℝ) x) p) (hW : 0 < logArgument PowerExtension.real c 1 f g p x)
    : HasDerivAt (fun t => (((((a + (b * (Real.log (c * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℝ) * ((b * p) * (((Real.log ((1 : ℝ) + ((-1 : ℝ) * (((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹) ^ (2 : ℕ)))⁻¹)))) + (Real.log ((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹))) + ((Real.log ((1 : ℝ) + ((-1 : ℝ) * (((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹) ^ (2 : ℕ)))⁻¹)))) + (Real.log ((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹))))))) * (Real.log (Real.sqrt ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) ^ (2 : ℕ))))) + ((b * p) * ((((((-1 : ℝ) * ((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)))) * (Heads.realPolyLog (2 : ℝ) (((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹) ^ (2 : ℕ)))⁻¹))) * ((Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ))))⁻¹) + (((Real.log ((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹)) ^ (2 : ℕ)) * ((2 : ℝ))⁻¹)) + (((((-1 : ℝ) * ((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)))) * (Heads.realPolyLog (2 : ℝ) (((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹) ^ (2 : ℕ)))⁻¹))) * ((Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ))))⁻¹) + (((Real.log ((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (Real.sqrt (((-1 : ℝ) * (f : ℝ)) * ((g : ℝ))⁻¹))) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹)) ^ (2 : ℕ)) * ((2 : ℝ))⁻¹))))) * (h)⁻¹))
      ((a + (b * (Real.log (c * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) p))))) * ((e + (h * x)))⁻¹) x := by
  have hp := rubiExtension03_04SimplePoleRealRoots_holds_real a b c f g p e h x hg hh hr hsep ha hD hW
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04SimplePoleRealRoots_translated_complex
    (a b c p e h x : ℂ) (f g : ℝ) (hg : g ≠ 0) (hh : h ≠ 0) (hr : 0 < -f/g)
    (hsep : quadratic (f : ℂ) (g : ℂ) (-e/h) ≠ 0)
    (ha : (x-(-e/h)).re ≠ 0)
    (hz₁ : ((x-(-e/h))/(ComplexFunctions.sqrt (-(f : ℂ)/(g : ℂ))-(-e/h))).re ≠ 1)
    (hz₂ : ((x-(-e/h))/(-ComplexFunctions.sqrt (-(f : ℂ)/(g : ℂ))-(-e/h))).re ≠ 1)
    (hD : PowerExtension.complex.powDefined (quadratic (f : ℂ) (g : ℂ) x) p) (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => (((((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((b * p) * (((Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹) ^ (2 : ℕ)))⁻¹)))) + (Complex.log ((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹))) + ((Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹) ^ (2 : ℕ)))⁻¹)))) + (Complex.log ((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹))))))) * (Complex.log (ComplexFunctions.sqrt ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) ^ (2 : ℕ))))) + ((b * p) * ((((((-1 : ℂ) * ((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)))) * (Heads.complexPolyLog (2 : ℂ) (((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹) ^ (2 : ℕ)))⁻¹))) * ((ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ))))⁻¹) + (((Complex.log ((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹)) ^ (2 : ℕ)) * ((2 : ℂ))⁻¹)) + (((((-1 : ℂ) * ((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)))) * (Heads.complexPolyLog (2 : ℂ) (((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹) ^ (2 : ℕ)))⁻¹))) * ((ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ))))⁻¹) + (((Complex.log ((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (ComplexFunctions.sqrt (((-1 : ℂ) * (f : ℂ)) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹)) ^ (2 : ℕ)) * ((2 : ℂ))⁻¹))))) * (h)⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) p))))) * ((e + (h * x)))⁻¹) x := by
  have hp := rubiExtension03_04SimplePoleRealRoots_holds_complex a b c p e h x f g hg hh hr hsep ha hz₁ hz₂ hD hW
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04SimplePoleAtRoot_translated_real
    (a b c f g p e h x : ℝ) (he : e ≠ 0) (hh : h ≠ 0) (hf : quadratic f g (-e/h) = 0)
    (hD : PowerExtension.real.powDefined (quadratic (f : ℝ) (g : ℝ) x) p) (hW : 0 < logArgument PowerExtension.real c 1 f g p x)
    : HasDerivAt (fun t => ((((((a + (b * (Real.log (c * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℝ) * ((b * p) * ((Real.log ((1 : ℝ) + ((-1 : ℝ) * (((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹) ^ (2 : ℕ)))⁻¹)))) + (Real.log ((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹)))))) * (Real.log (Real.sqrt ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) ^ (2 : ℕ))))) + ((-1 : ℝ) * (((b * p) * ((Real.log (Real.sqrt ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) ^ (2 : ℕ)))) ^ (2 : ℕ))) * ((2 : ℝ))⁻¹))) + ((b * p) * (((((-1 : ℝ) * ((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)))) * (Heads.realPolyLog (2 : ℝ) (((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹) ^ (2 : ℕ)))⁻¹))) * ((Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ))))⁻¹) + (((Real.log ((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * ((((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)) + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹)) ^ (2 : ℕ)) * ((2 : ℝ))⁻¹)))) * (h)⁻¹))
      ((a + (b * (Real.log (c * (PowerExtension.real.pow ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))) p))))) * ((e + (h * x)))⁻¹) x := by
  have hp := rubiExtension03_04SimplePoleAtRoot_holds_real a b c f g p e h x he hh hf hD hW
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04SimplePoleAtRoot_translated_complex
    (a b c f g p e h x : ℂ) (he : e ≠ 0) (hh : h ≠ 0) (hf : quadratic f g (-e/h) = 0)
    (ha : (x-(-e/h)).re ≠ 0)
    (hz : ((x-(-e/h))/(-(-e/h)-(-e/h))).re ≠ 1)
    (hD : PowerExtension.complex.powDefined (quadratic (f : ℂ) (g : ℂ) x) p) (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => ((((((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((b * p) * ((Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹) ^ (2 : ℕ)))⁻¹)))) + (Complex.log ((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹)))))) * (Complex.log (ComplexFunctions.sqrt ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) ^ (2 : ℕ))))) + ((-1 : ℂ) * (((b * p) * ((Complex.log (ComplexFunctions.sqrt ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) ^ (2 : ℕ)))) ^ (2 : ℕ))) * ((2 : ℂ))⁻¹))) + ((b * p) * (((((-1 : ℂ) * ((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)))) * (Heads.complexPolyLog (2 : ℂ) (((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹) * ((((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹) ^ (2 : ℕ)))⁻¹))) * ((ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ))))⁻¹) + (((Complex.log ((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹)) ^ (2 : ℕ)) * ((2 : ℂ))⁻¹)))) * (h)⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) p))))) * ((e + (h * x)))⁻¹) x := by
  have hp := rubiExtension03_04SimplePoleAtRoot_holds_complex a b c f g p e h x he hh hf ha hz hD hW
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04SimplePoleDoubleLogRoot_translated_real
    (a b c g p e h x : ℝ) (he : e ≠ 0) (hh : h ≠ 0)
    (ha : e+h*x ≠ 0)
    (hD : PowerExtension.real.powDefined (quadratic (0 : ℝ) (g : ℝ) x) p) (hW : 0 < logArgument PowerExtension.real c 1 0 g p x)
    : HasDerivAt (fun t => (((((a + (b * (Real.log (c * (PowerExtension.real.pow ((g : ℝ) * (t ^ (2 : ℕ))) p))))) + ((-1 : ℝ) * ((((2 : ℝ) * b) * p) * ((Real.log ((1 : ℝ) + ((-1 : ℝ) * (((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹) * ((((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹) ^ (2 : ℕ)))⁻¹)))) + (Real.log ((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹)))))) * (Real.log (Real.sqrt ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) ^ (2 : ℕ))))) + ((((2 : ℝ) * b) * p) * (((((-1 : ℝ) * ((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹)))) * (Heads.realPolyLog (2 : ℝ) (((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹) * ((((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹) ^ (2 : ℕ)))⁻¹))) * ((Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ))))⁻¹) + (((Real.log ((((1 : ℝ) + ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹)) + (Real.sqrt (((1 : ℝ) + ((-1 : ℝ) * ((t + ((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹))) * (((-1 : ℝ) * (((-1 : ℝ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℝ))⁻¹)) ^ (2 : ℕ)) * ((2 : ℝ))⁻¹)))) * (h)⁻¹))
      ((a + (b * (Real.log (c * (PowerExtension.real.pow ((g : ℝ) * (x ^ (2 : ℕ))) p))))) * ((e + (h * x)))⁻¹) x := by
  have hp := rubiExtension03_04SimplePoleDoubleLogRoot_holds_real a b c g p e h x he hh ha hD hW
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04SimplePoleDoubleLogRoot_translated_complex
    (a b c g p e h x : ℂ) (he : e ≠ 0) (hh : h ≠ 0)
    (ha : (x-(-e/h)).re ≠ 0)
    (hz : ((x-(-e/h))/(-(-e/h))).re ≠ 1)
    (hD : PowerExtension.complex.powDefined (quadratic (0 : ℂ) (g : ℂ) x) p) (hW : logArgument PowerExtension.complex c 1 0 g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => (((((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((g : ℂ) * (t ^ (2 : ℕ))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * ((Complex.log ((1 : ℂ) + ((-1 : ℂ) * (((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹) * ((((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹) ^ (2 : ℕ)))⁻¹)))) + (Complex.log ((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹)))))) * (Complex.log (ComplexFunctions.sqrt ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) ^ (2 : ℕ))))) + ((((2 : ℂ) * b) * p) * (((((-1 : ℂ) * ((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹)))) * (Heads.complexPolyLog (2 : ℂ) (((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹) * ((((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹) ^ (2 : ℕ)))⁻¹))) * ((ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ))))⁻¹) + (((Complex.log ((((1 : ℂ) + ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹)) + (ComplexFunctions.sqrt (((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹)))⁻¹))) ^ (2 : ℕ)))) * ((2 : ℂ))⁻¹)) ^ (2 : ℕ)) * ((2 : ℂ))⁻¹)))) * (h)⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((g : ℂ) * (x ^ (2 : ℕ))) p))))) * ((e + (h * x)))⁻¹) x := by
  have hp := rubiExtension03_04SimplePoleDoubleLogRoot_holds_complex a b c g p e h x he hh ha hz hD hW
  convert hp using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04SplitReciprocalPole_translated_real
    (a b c d f g p x : ℝ) (hf : f ≠ 0) (hx : x ≠ 0) (hQ : quadratic f g x ≠ 0)
    (I1 I2 : ℝ → ℝ)
    (hu : HasDerivAt I1 ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p))))) * (x)⁻¹) x)
    (hv : HasDerivAt I2 ((x * (a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p)))))) * (((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ)))))⁻¹) x)
    : HasDerivAt (fun t => (((I1 t) + ((-1 : ℝ) * ((g : ℝ) * (I2 t)))) * ((f : ℝ))⁻¹))
      ((a + (b * (Real.log (c * (PowerExtension.real.pow ((d * (f : ℝ)) + ((d * (g : ℝ)) * (x ^ (2 : ℕ)))) p))))) * ((x * ((f : ℝ) + ((g : ℝ) * (x ^ (2 : ℕ))))))⁻¹) x := by
  have align (t : ℝ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04SplitReciprocalPole_holds_real a b c d f g p x hf hx hQ I1 I2
  have hp := h (by simpa [logFactor, logArgument, quadratic, align, div_eq_mul_inv] using hu)
    (by convert hv using 1; simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring)
  convert hp using 1
  · funext t; ring
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv, mul_inv_rev]

theorem rubiExtension03_04SplitReciprocalPole_translated_complex
    (a b c d f g p x : ℂ) (hf : f ≠ 0) (hx : x ≠ 0) (hQ : quadratic f g x ≠ 0)
    (I1 I2 : ℂ → ℂ)
    (hu : HasDerivAt I1 ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p))))) * (x)⁻¹) x)
    (hv : HasDerivAt I2 ((x * (a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p)))))) * (((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))))⁻¹) x)
    : HasDerivAt (fun t => (((I1 t) + ((-1 : ℂ) * ((g : ℂ) * (I2 t)))) * ((f : ℂ))⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p))))) * ((x * ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ))))))⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04SplitReciprocalPole_holds_complex a b c d f g p x hf hx hQ I1 I2
  have hp := h (by simpa [logFactor, logArgument, quadratic, align, div_eq_mul_inv] using hu)
    (by convert hv using 1; simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring)
  convert hp using 1
  · funext t; ring
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv, mul_inv_rev]

theorem rubiExtension03_04CircularArcsinhPair_translated_complex
    (a b c d p x : ℂ) (f g : ℝ) (hf : 0 < f) (hg : g < 0)
    (hQ : quadratic (f : ℂ) (g : ℂ) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) (g : ℂ) x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => (((((((ComplexFunctions.arcsinh (((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ)))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹) * t)) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp (((-1 : ℂ) * (2 : ℂ)) * (ComplexFunctions.arcsinh (((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ)))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹) * t)))))))))))) + ((-1 : ℂ) * ((b * p) * ((ComplexFunctions.arcsinh (((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ)))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹) * t)) ^ (2 : ℕ))))) + ((b * p) * (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * (Complex.exp (((-1 : ℂ) * (2 : ℂ)) * (ComplexFunctions.arcsinh (((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ)))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹) * t)))))))) * ((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ)))))⁻¹) + (((((ComplexFunctions.arcsinh ((((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹) * t)) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((-1 : ℂ) * (Complex.exp (((-1 : ℂ) * (2 : ℂ)) * (ComplexFunctions.arcsinh ((((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹) * t)))))))))))) + ((-1 : ℂ) * ((b * p) * ((ComplexFunctions.arcsinh ((((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹) * t)) ^ (2 : ℕ))))) + ((b * p) * (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * (Complex.exp (((-1 : ℂ) * (2 : ℂ)) * (ComplexFunctions.arcsinh ((((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ))))) * ((ComplexFunctions.sqrt (f : ℂ)))⁻¹) * t)))))))) * (((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (g : ℂ))))))⁻¹)) * ((2 : ℂ))⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p))))) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ))))))⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04CircularArcsinhPair_holds_complex a b c d p x f g hf hg hQ hD hW
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04ExteriorArctanhPair_translated_complex
    (a b c d g p x : ℂ) (f : ℝ) (hf : f < 0)
    (hQ : quadratic (f : ℂ) (g : ℂ) x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic (f : ℂ) (g : ℂ) x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => (((((((-1 : ℂ) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * (Complex.log ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ)))))⁻¹)))))) * (ComplexFunctions.arctanh ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ)))))⁻¹))) + ((-1 : ℂ) * ((b * p) * (((Heads.complexPolyLog (2 : ℂ) ((1 : ℂ) + ((-1 : ℂ) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ)))))⁻¹)))) + ((Complex.log ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ)))))⁻¹)) * (Complex.log ((1 : ℂ) + ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ)))))⁻¹))))) + (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * ((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ)))))⁻¹))))))) * ((Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ)))))⁻¹) + (((((-1 : ℂ) * ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((((2 : ℂ) * b) * p) * (Complex.log ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * (((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))))⁻¹)))))) * (ComplexFunctions.arctanh ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * (((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))))⁻¹))) + ((-1 : ℂ) * ((b * p) * (((Heads.complexPolyLog (2 : ℂ) ((1 : ℂ) + ((-1 : ℂ) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * (((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))))⁻¹)))) + ((Complex.log ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * (((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))))⁻¹)) * (Complex.log ((1 : ℂ) + ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * (((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))))⁻¹))))) + (Heads.complexPolyLog (2 : ℂ) ((-1 : ℂ) * ((ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ))))) * (((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))))⁻¹))))))) * (((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((-1 : ℂ) * (f : ℂ))))))⁻¹)) * ((2 : ℂ))⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((d * (f : ℂ)) + ((d * (g : ℂ)) * (x ^ (2 : ℕ)))) p))))) * ((x * (ComplexFunctions.sqrt ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))))))⁻¹) x := by
  have align (t : ℂ) : d*f + (d*g)*t^2 = d*(f+g*t^2) := by ring
  have h := rubiExtension03_04ExteriorArctanhPair_holds_complex a b c d g p x f hf hQ hD hW
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, align, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04SimplePoleConjugateRoots_translated_complex
    (a b c p e h x : ℂ) (f g : ℝ) (hg : g ≠ 0) (hh : h ≠ 0) (hr : 0 < f/g)
    (hsep : quadratic (f : ℂ) (g : ℂ) (-e/h) ≠ 0)
    (ha : (x-(-e/h)).re ≠ 0)
    (hz₁ : (x-(-e/h))/(Complex.I*ComplexFunctions.sqrt ((f : ℂ)/(g : ℂ))-(-e/h)) ∈ Heads.polyLogPlane)
    (hz₂ : (x-(-e/h))/(-(Complex.I*ComplexFunctions.sqrt ((f : ℂ)/(g : ℂ)))-(-e/h)) ∈ Heads.polyLogPlane)
    (hD : PowerExtension.complex.powDefined (quadratic (f : ℂ) (g : ℂ) x) p)
    (hW : logArgument PowerExtension.complex c 1 f g p x ∈ Complex.slitPlane)
    : HasDerivAt (fun t => (((((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (t ^ (2 : ℕ)))) p))))) + ((-1 : ℂ) * ((b * p) * ((Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((Complex.I * (ComplexFunctions.sqrt ((f : ℂ) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)))) + (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((f : ℂ) * ((g : ℂ))⁻¹)))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)))))))) * (Complex.log (ComplexFunctions.sqrt ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) ^ (2 : ℕ))))) + ((-1 : ℂ) * ((b * p) * ((Heads.complexPolyLog (2 : ℂ) ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * (((Complex.I * (ComplexFunctions.sqrt ((f : ℂ) * ((g : ℂ))⁻¹))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)) + (Heads.complexPolyLog (2 : ℂ) ((t + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))) * ((((-1 : ℂ) * (Complex.I * (ComplexFunctions.sqrt ((f : ℂ) * ((g : ℂ))⁻¹)))) + ((-1 : ℂ) * (((-1 : ℂ) * e) * (h)⁻¹))))⁻¹)))))) * (h)⁻¹))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow ((f : ℂ) + ((g : ℂ) * (x ^ (2 : ℕ)))) p))))) * ((e + (h * x)))⁻¹) x := by
  have h := rubiExtension03_04SimplePoleConjugateRoots_holds_complex a b c p e h x f g hg hh hr hsep ha hz₁ hz₂ hD hW
  convert h using 1
  · funext t
    simp [logFactor, logArgument, quadratic, div_eq_mul_inv]
    all_goals ring_nf <;> simp
  · simp [logFactor, logArgument, quadratic, div_eq_mul_inv] <;> ring_nf <;> simp

theorem rubiExtension03_04AffineLogAtZero_translated_real
    (a b c d e p x : ℝ) (hx : 0 < x) (hSign : 0 < e/d)
    (hQ : PowerExtension.real.powDefined (d+e*x) p) (hA : 0 < affineLogArg PowerExtension.real c d e p x) :
    HasDerivAt (fun t => ((((a + (b * (Real.log (c * (PowerExtension.real.pow (d + (e * t)) p))))) + ((-1 : ℝ) * ((b * p) * (Real.log ((1 : ℝ) + ((-1 : ℝ) * ((((-1 : ℝ) * e) * t) * (d)⁻¹))))))) * (Real.log t)) + ((-1 : ℝ) * ((b * p) * (Heads.realPolyLog (2 : ℝ) ((((-1 : ℝ) * e) * t) * (d)⁻¹))))))
      ((a + (b * (Real.log (c * (PowerExtension.real.pow (d + (e * x)) p))))) * (x)⁻¹) x := by
  have hz := affine_log_at_zero_chart_real hSign hx
  have hn := hSign.ne'
  have hd : d ≠ 0 := fun hd => hn (by simp [hd])
  have he : e ≠ 0 := fun he => hn (by simp [he])
  have h := rubiExtension03_04AffineLogAtZero_holds_real a b c d e p x hd he hx.ne' hz hQ hA
  convert h using 1
  · funext t
    simp [affineLog, affineLogArg, div_eq_mul_inv, sub_eq_add_neg] <;> ring_nf <;> simp
  · simp [affineLog, affineLogArg, div_eq_mul_inv]

theorem rubiExtension03_04AffineLogAtZero_translated_complex
    (a b c d e p x : ℂ) (hx : x ∈ Complex.slitPlane) (hSign : ∃ q : ℝ, 0 < q ∧ e/d = q)
    (hQ : PowerExtension.complex.powDefined (d+e*x) p) (hA : affineLogArg PowerExtension.complex c d e p x ∈ Complex.slitPlane) :
    HasDerivAt (fun t => ((((a + (b * (Complex.log (c * (PowerExtension.complex.pow (d + (e * t)) p))))) + ((-1 : ℂ) * ((b * p) * (Complex.log ((1 : ℂ) + ((-1 : ℂ) * ((((-1 : ℂ) * e) * t) * (d)⁻¹))))))) * (Complex.log t)) + ((-1 : ℂ) * ((b * p) * (Heads.complexPolyLog (2 : ℂ) ((((-1 : ℂ) * e) * t) * (d)⁻¹))))))
      ((a + (b * (Complex.log (c * (PowerExtension.complex.pow (d + (e * x)) p))))) * (x)⁻¹) x := by
  have hz := affine_log_at_zero_chart_complex hSign hx
  obtain ⟨q, hq, heq⟩ := hSign
  have hn : e/d ≠ 0 := by rw [heq]; exact_mod_cast hq.ne'
  have hd : d ≠ 0 := fun hd => hn (by simp [hd])
  have he : e ≠ 0 := fun he => hn (by simp [he])
  have h := rubiExtension03_04AffineLogAtZero_holds_complex a b c d e p x hd he hx hz hQ hA
  convert h using 1
  · funext t
    simp [affineLog, affineLogArg, div_eq_mul_inv, sub_eq_add_neg] <;> ring_nf <;> simp
  · simp [affineLog, affineLogArg, div_eq_mul_inv]

end OSR.RubiExtension.Logarithms
