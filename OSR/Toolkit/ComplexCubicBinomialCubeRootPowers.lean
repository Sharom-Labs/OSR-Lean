module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.ComplexCubicBinomialCubeRoot

/-!
# The antiderivatives of `(a + b x³)^(-1/3)` and `x (a + b x³)^(-2/3)` over ℂ

With `q³ = b`, off the cuts of the logarithm and the inverse tangent. The second is a special case of the one with another cubic binomial.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The antiderivative of `(a + b x³)^(-1/3)`, with `q³ = b`. -/
theorem hasDerivAt_complex_cubic_binomial_neg_one_third {a b q s t : ℂ} (hu : a + b * t ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3)
    (hq : q ^ 3 = b) (q0 : q ≠ 0)
    (h1 : 1 + ((1 + 2 * q * t * ((a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h3 : (a + b * t ^ 3) ^ (3⁻¹ : ℂ) + -1 * q * t ∈ Complex.slitPlane) :
    HasDerivAt (fun v => ComplexFunctions.arctan ((1 + 2 * q * v * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) * (s * q)⁻¹ +
        -1 * Complex.log ((a + b * v ^ 3) ^ (3⁻¹ : ℂ) + -1 * q * v) * (2 * q)⁻¹) ((a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹ t := by
  obtain ⟨S3, S0, dS⟩ := complex_cube_root_of_cubic_binomial hu
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have dA := ((Toolkit.ArctanDerivativeLaws.complex_away_from_log_cut HeadInterpretation.none).arctan _ h1).comp t
    (((((hasDerivAt_id' t).const_mul (2 * q)).fun_mul (dS.fun_inv S0)).const_add 1).mul_const s⁻¹)
  have dL := (Complex.hasDerivAt_log h3).comp t (dS.fun_add ((hasDerivAt_id' t).const_mul (-1 * q)))
  refine ((dA.mul_const (s * q)⁻¹).add ((dL.const_mul (-1)).mul_const (2 * q)⁻¹)).congr_deriv ?_
  have m0 := Complex.slitPlane_ne_zero h3
  have n0 := Complex.slitPlane_ne_zero h1
  rw [cube_root_arctangent_square hs S0] at n0 ⊢
  generalize (a + b * t ^ 3) ^ (3⁻¹ : ℂ) = S at *
  have n1 := left_ne_zero_of_mul (right_ne_zero_of_mul n0)
  have ea : a = (S + -1 * q * t) * (q ^ 2 * t ^ 2 + q * t * S + S ^ 2) := by linear_combination -S3 + t ^ 3 * hq
  have ed : S ^ 3 - b * t ^ 3 = a := by linear_combination S3
  have T1 : (4 * 3⁻¹ * ((q ^ 2 * t ^ 2 + q * t * S + S ^ 2) * (S ^ 2)⁻¹))⁻¹ * ((2 * q * 1 * S⁻¹ + 2 * q * t * (-(b * t ^ 2 * (S ^ 2)⁻¹) / S ^ 2)) * s⁻¹) * (s * q)⁻¹ =
      (S + -1 * q * t) * (2 * S ^ 2)⁻¹ := by
    have e : 2 * q * 1 * S⁻¹ + 2 * q * t * (-(b * t ^ 2 * (S ^ 2)⁻¹) / S ^ 2) = 2 * q * a * (S ^ 4)⁻¹ := by rw [← ed]; field_simp; ring
    rw [e, ea]
    generalize q ^ 2 * t ^ 2 + q * t * S + S ^ 2 = N at *
    generalize S + -1 * q * t = M at *
    field_simp
    linear_combination -4 * hs
  rw [T1, ← hq]
  clear T1 ea ed n0 n1
  generalize hM : S + -1 * q * t = M at *
  field_simp
  linear_combination (S - M + q * t) * hM

/-- The antiderivative of `x (a + b x³)^(-2/3)`, with `q³ = b`. -/
theorem hasDerivAt_complex_cubic_binomial_neg_two_thirds {a b q s t : ℂ} (hu : a + b * t ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3)
    (hq : q ^ 3 = b) (q0 : q ≠ 0) (a0 : a ≠ 0)
    (h1 : 1 + ((1 + 2 * q * t * ((a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h3 : q * t + -1 * (a + b * t ^ 3) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -1 * ComplexFunctions.arctan ((1 + 2 * q * v * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) * (s * q ^ 2)⁻¹ +
        -1 * Complex.log (q * v + -1 * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) * (2 * q ^ 2)⁻¹) (t * (((a + b * t ^ 3) ^ (3⁻¹ : ℂ)) ^ 2)⁻¹) t := by
  simpa using hasDerivAt_complex_cubic_binomial_two_thirds (c := 1) (d := 0) hu hs (by linear_combination hq) q0 a0 one_ne_zero h1 (by simp) h3

/-- The listed expressions of the two antiderivatives vary. -/
theorem cubic_binomial_powers_vary {a b q s t : ℂ} (hs : s ^ 2 = 3) (q0 : q ≠ 0) (a0 : a ≠ 0) (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 3 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + ((1 + 2 * q * v * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2) ∧
      HasNonzeroDerivativeNear t (fun v => (a + b * v ^ 3) ^ (3⁻¹ : ℂ) + -1 * q * v) ∧
      HasNonzeroDerivativeNear t fun v => q * v + -1 * (a + b * v ^ 3) ^ (3⁻¹ : ℂ) := by
  obtain ⟨V1, -, V3⟩ := cubic_binomial_two_thirds_varies (c := 0) hs q0 a0 one_ne_zero hu
  exact ⟨V1, (V3.const_mul (neg_ne_zero.2 one_ne_zero)).congr fun v => by ring, V3⟩

end OSR.Toolkit
