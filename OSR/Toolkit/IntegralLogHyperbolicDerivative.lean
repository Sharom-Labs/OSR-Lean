module

public import OSR.HeadSemantics
import OSR.FractionalPower.WithExt

@[expose] public section

/-! # Hyperbolic combinations insensitive to the logarithm jump -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower Filter Topology

/-- Composing sinh and cosh with `A + j*log(U)` does not require a
logarithm derivative when `j` is integral: each exponential is an integer power. -/
theorem integral_log_hyperbolic_derivatives {U : ℂ → ℂ} {A q t : ℂ} (j : ℤ)
    (hU : HasDerivAt U (q * U t) t) (h0 : U t ≠ 0) :
    HasDerivAt (fun v => Complex.sinh (A + j * Complex.log (U v)))
      (j * q * Complex.cosh (A + j * Complex.log (U t))) t ∧
    HasDerivAt (fun v => Complex.cosh (A + j * Complex.log (U v)))
      (j * q * Complex.sinh (A + j * Complex.log (U t))) t := by
  let K := PowerDerivativeLaws.complexWithHeads HeadInterpretation.none
  have hd (k : ℤ) : HasDerivAt (fun v => U v ^ (k : ℂ)) (k * q * U t ^ (k : ℂ)) t := by
    refine ((K.deriv (U t) k (K.int_defined _ _ h0)).comp t hU).congr_deriv ?_
    change (k : ℂ) * U t ^ ((k : ℂ) - 1) * (q * U t) = _
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h0, Complex.cpow_neg_one]
    field_simp
  have e (B : ℂ) (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
      Complex.exp (B + k * Complex.log z) = Complex.exp B * z ^ (k : ℂ) := by
    rw [Complex.exp_add, Complex.cpow_def_of_ne_zero hz, mul_comm (Complex.log z)]
  have ee (v : ℂ) (hv : U v ≠ 0) :
      Complex.exp (-(A + (j : ℂ) * Complex.log (U v))) = Complex.exp (-A) * U v ^ ((-j : ℤ) : ℂ) := by
    rw [show -(A + (j : ℂ) * Complex.log (U v)) = -A + ((-j : ℤ) : ℂ) * Complex.log (U v) by push_cast; ring, e _ _ hv]
  have hn : ∀ᶠ v in 𝓝 t, U v ≠ 0 := hU.continuousAt.eventually_ne h0
  have h1 := (hd j).const_mul (Complex.exp A)
  have h2 := (hd (-j)).const_mul (Complex.exp (-A))
  constructor
  · refine (((h1.sub h2).div_const 2).congr_of_eventuallyEq (hn.mono fun v hv => ?_)).congr_deriv ?_
    · rw [Complex.sinh, e _ _ hv, ee v hv]; rfl
    · rw [Complex.cosh, e _ _ h0, ee t h0]
      push_cast
      ring
  · refine (((h1.add h2).div_const 2).congr_of_eventuallyEq (hn.mono fun v hv => ?_)).congr_deriv ?_
    · rw [Complex.cosh, e _ _ hv, ee v hv]; rfl
    · rw [Complex.sinh, e _ _ h0, ee t h0]
      push_cast
      ring

/-- The logarithmic derivative of `c*x^n` follows from source power definedness. -/
theorem integral_log_coordinate_hyperbolic_derivatives {E : HeadInterpretation ℂ} {c A n t : ℂ}
    (j : ℤ) (hn : (PowerExtension.complexWithHeads E).powDefined t n) (hc : c * t ^ n ≠ 0) :
    HasDerivAt (fun v : ℂ => Complex.sinh (A + j * Complex.log (c * v ^ n)))
      (j * n * t⁻¹ * Complex.cosh (A + j * Complex.log (c * t ^ n))) t ∧
    HasDerivAt (fun v : ℂ => Complex.cosh (A + j * Complex.log (c * v ^ n)))
      (j * n * t⁻¹ * Complex.sinh (A + j * Complex.log (c * t ^ n))) t := by
  let K := PowerDerivativeLaws.complexWithHeads E
  have ht := K.ne_zero _ _ hn
  have hD : HasDerivAt (fun v : ℂ => c * v ^ n) (n * t⁻¹ * (c * t ^ n)) t := by
    refine ((K.deriv _ _ hn).const_mul c).congr_deriv ?_
    change c * (n * t ^ (n - 1)) = _
    rw [sub_eq_add_neg, Complex.cpow_add _ _ ht, Complex.cpow_neg_one]
    ring
  simpa only [mul_assoc] using integral_log_hyperbolic_derivatives j hD hc

/-- The same derivative formulas hold at zero coordinate order, when the
logarithm is constant even if the hyperbolic order is not integral. -/
theorem log_coordinate_hyperbolic_derivatives_of_int_or_constant {E : HeadInterpretation ℂ}
    {c A k n t : ℂ} (hk : (∃ j : ℤ, k = j) ∨ n = 0)
    (hn : (PowerExtension.complexWithHeads E).powDefined t n) (hc : c * t ^ n ≠ 0) :
    HasDerivAt (fun v : ℂ => Complex.sinh (A + k * Complex.log (c * v ^ n)))
      (k * n * t⁻¹ * Complex.cosh (A + k * Complex.log (c * t ^ n))) t ∧
    HasDerivAt (fun v : ℂ => Complex.cosh (A + k * Complex.log (c * v ^ n)))
      (k * n * t⁻¹ * Complex.sinh (A + k * Complex.log (c * t ^ n))) t := by
  rcases hk with ⟨j, rfl⟩ | rfl
  · exact integral_log_coordinate_hyperbolic_derivatives j hn hc
  · simp only [Complex.cpow_zero, mul_one, mul_zero, zero_mul]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

end OSR.Toolkit
