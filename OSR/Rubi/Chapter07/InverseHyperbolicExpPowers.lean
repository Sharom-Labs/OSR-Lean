module

public import OSR.FractionalPower.Semantics
import OSR.FractionalPower.ComplexArccosh
import OSR.MappingEvidence.InverseFunctions
import OSR.Toolkit.ExponentialInverseHyperbolic

@[expose] public section

/-! # Principal powers of exponentials of inverse hyperbolic functions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem complex_exp_mem_slit_of_inverse {z v : ℂ} {sign : ℝ}
    (h : z = (Complex.exp v + sign * (Complex.exp v)⁻¹) / 2)
    (hreal : z.im = 0 → v.im = 0) : Complex.exp v ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hw : (Complex.exp v).im = 0
  · left
    have hW : ((Complex.exp v).re : ℂ) = Complex.exp v := by
      apply Complex.ext <;> simp [hw]
    have hz : z.im = 0 := by
      rw [h, ← hW]
      norm_cast
    rw [Complex.exp_re, hreal hz, Real.cos_zero, mul_one]
    exact Real.exp_pos _
  · exact Or.inr hw

private theorem exp_arcsinh_slit {z : ℂ} (hz : FieldInterpretation.complex.fnDefined .arcsinh z) :
    Complex.exp (ComplexFunctions.arcsinh z) ∈ Complex.slitPlane := by
  apply complex_exp_mem_slit_of_inverse (sign := -1) (z := z)
  · have h : Complex.sinh (ComplexFunctions.arcsinh z) = z :=
      InverseFunctionValueLaws.complex.sinh_arcsinh z hz
    simpa only [Complex.sinh, Complex.exp_neg, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
      sub_eq_add_neg] using h.symm
  · intro hi
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    rw [← he, OSR.MappingEvidence.arcsinh_ofReal]
    exact Complex.ofReal_im _

private theorem exp_arccosh_slit {z : ℂ} (hz : z - 1 ∈ Complex.slitPlane) :
    Complex.exp (ComplexFunctions.arccosh z) ∈ Complex.slitPlane := by
  apply complex_exp_mem_slit_of_inverse (sign := 1) (z := z)
  · simpa only [Complex.cosh, Complex.exp_neg, Complex.ofReal_one, one_mul] using
      (ComplexArccosh.cosh_arccosh z).symm
  · intro hi
    have hh : 1 ≤ z.re := by
      rw [Complex.mem_slitPlane_iff] at hz
      simp [Complex.sub_re, Complex.sub_im, hi] at hz
      linarith
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    rw [← he, ComplexArccosh.arccosh_ofReal hh]
    exact Complex.ofReal_im _

/-- A real exponential raised to any real power. -/
theorem real_exp_pow_unrestricted (v p : ℝ) :
    PowerExtension.real.powDefined (Real.exp v) p ∧
      PowerExtension.real.pow (Real.exp v) p = Real.exp (p * v) := by
  refine ⟨Or.inl (Real.exp_pos _), ?_⟩
  change (Real.exp v) ^ p = _
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

private theorem complex_exp_pow_unrestricted {v : ℂ} (hl : Complex.log (Complex.exp v) = v)
    (hs : Complex.exp v ∈ Complex.slitPlane) (p : ℂ) :
    PowerExtension.complex.powDefined (Complex.exp v) p ∧
      PowerExtension.complex.pow (Complex.exp v) p = Complex.exp (p * v) := by
  refine ⟨Or.inl hs, ?_⟩
  change (Complex.exp v) ^ p = _
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), hl, mul_comm]

/-- Every exponent is allowed on the exponential of a defined inverse hyperbolic sine. -/
theorem exp_arcsinh_pow_unrestricted_complex (z n : ℂ) (h : FieldInterpretation.complex.fnDefined .arcsinh z) :
    PowerExtension.complex.powDefined (Complex.exp (ComplexFunctions.arcsinh z)) n ∧
      PowerExtension.complex.pow (Complex.exp (ComplexFunctions.arcsinh z)) n =
        Complex.exp (n * ComplexFunctions.arcsinh z) := by
  have he : Complex.exp (ComplexFunctions.arcsinh z) = z + ComplexFunctions.sqrt (1 + z ^ 2) :=
    (ExponentialOfInverseHyperbolicLaws.complexWithHeads _).arcsinh z h
  exact complex_exp_pow_unrestricted (by rw [he]; exact (OSR.MappingEvidence.arcsinh_eq_log z).symm)
    (exp_arcsinh_slit h) n

/-- Every exponent is allowed on the exponential of a defined inverse hyperbolic cosine. -/
theorem exp_arccosh_pow_unrestricted_complex (z n : ℂ) (h : FieldInterpretation.complex.fnDefined .arccosh z) :
    PowerExtension.complex.powDefined (Complex.exp (ComplexFunctions.arccosh z)) n ∧
      PowerExtension.complex.pow (Complex.exp (ComplexFunctions.arccosh z)) n =
        Complex.exp (n * ComplexFunctions.arccosh z) :=
  complex_exp_pow_unrestricted (by rw [(ComplexArccosh.exp_arccosh z).1]; rfl) (exp_arccosh_slit h) n

end OSR.Rubi
