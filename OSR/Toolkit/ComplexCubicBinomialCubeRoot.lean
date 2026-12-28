module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.ComplexCubeRootQuotient

/-!
# The antiderivatives of `x / ((a + b x³)^(2/3) (c + d x³))` and `1 / ((a + b x³)^(1/3) (c + d x³))` over ℂ

The three printed terms off the cuts of the two logarithms and of the arctangent, and the proof that the listed expressions vary near
every point.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The principal cube root of a cubic binomial that is off the cut. -/
theorem complex_cube_root_of_cubic_binomial {a b v : ℂ} (hv : a + b * v ^ 3 ∈ Complex.slitPlane) :
    ((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 3 = a + b * v ^ 3 ∧ (a + b * v ^ 3) ^ (3⁻¹ : ℂ) ≠ 0 ∧
      HasDerivAt (fun v => (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) (b * v ^ 2 * (((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 2)⁻¹) v := by
  have hU : HasDerivAt (fun v : ℂ => a + b * v ^ 3) (b * (3 * v ^ 2)) v := by simpa using (((hasDerivAt_id' v).fun_pow 3).const_mul b).const_add a
  obtain ⟨r3, r0, dr⟩ := complex_third_power_and_derivative hU hv
  dsimp only at r3 r0 dr
  refine ⟨r3, r0, dr.congr_deriv ?_⟩
  generalize (a + b * v ^ 3) ^ (3⁻¹ : ℂ) = r at *
  rw [← r3]
  field_simp

/-- One plus the square of the arctangent's argument. -/
theorem cube_root_arctangent_square {s q v S : ℂ} (hs : s ^ 2 = 3) (S0 : S ≠ 0) :
    1 + ((1 + 2 * q * v * S⁻¹) * s⁻¹) ^ 2 = 4 * 3⁻¹ * ((q ^ 2 * v ^ 2 + q * v * S + S ^ 2) * (S ^ 2)⁻¹) := by
  rw [mul_pow, inv_pow, hs]
  field_simp
  ring

/-- The antiderivative of `x / ((a + b x³)^(2/3) (c + d x³))`, with `q³ = (b c - a d)/c`. -/
theorem hasDerivAt_complex_cubic_binomial_two_thirds {a b c d q s t : ℂ} (hu : a + b * t ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3)
    (hq : q ^ 3 * c = b * c - a * d) (q0 : q ≠ 0) (a0 : a ≠ 0) (c0 : c ≠ 0)
    (h1 : 1 + ((1 + 2 * q * t * ((a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 ∈ Complex.slitPlane) (h2 : c + d * t ^ 3 ∈ Complex.slitPlane)
    (h3 : q * t + -1 * (a + b * t ^ 3) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -1 * ComplexFunctions.arctan ((1 + 2 * q * v * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) * (s * c * q ^ 2)⁻¹ +
        Complex.log (c + d * v ^ 3) * (6 * c * q ^ 2)⁻¹ + -1 * Complex.log (q * v + -1 * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) * (2 * c * q ^ 2)⁻¹)
      (t * (((a + b * t ^ 3) ^ (3⁻¹ : ℂ)) ^ 2 * (c + d * t ^ 3))⁻¹) t := by
  obtain ⟨S3, S0, dS⟩ := complex_cube_root_of_cubic_binomial hu
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have dJ : HasDerivAt (fun v : ℂ => c + d * v ^ 3) (d * (3 * t ^ 2)) t := by simpa using (((hasDerivAt_id' t).fun_pow 3).const_mul d).const_add c
  have dA := ((Toolkit.ArctanDerivativeLaws.complex_away_from_log_cut HeadInterpretation.none).arctan _ h1).comp t
    (((((hasDerivAt_id' t).const_mul (2 * q)).fun_mul (dS.fun_inv S0)).const_add 1).mul_const s⁻¹)
  have dW := (Complex.hasDerivAt_log h2).comp t dJ
  have dL := (Complex.hasDerivAt_log h3).comp t (((hasDerivAt_id' t).const_mul q).fun_add (dS.const_mul (-1)))
  refine ((((dA.const_mul (-1)).mul_const (s * c * q ^ 2)⁻¹).add (dW.mul_const (6 * c * q ^ 2)⁻¹)).add
    ((dL.const_mul (-1)).mul_const (2 * c * q ^ 2)⁻¹)).congr_deriv ?_
  have j0 := Complex.slitPlane_ne_zero h2
  have m0 := Complex.slitPlane_ne_zero h3
  have n0 := Complex.slitPlane_ne_zero h1
  rw [cube_root_arctangent_square hs S0] at n0 ⊢
  generalize (a + b * t ^ 3) ^ (3⁻¹ : ℂ) = S at *
  have e : a * (c + d * t ^ 3) = -(c * ((q * t + -1 * S) * (q ^ 2 * t ^ 2 + q * t * S + S ^ 2))) := by linear_combination -c * S3 + t ^ 3 * hq
  have ed : a * d = b * c - q ^ 3 * c := by linear_combination hq
  have n1 := left_ne_zero_of_mul (right_ne_zero_of_mul n0)
  have ea : a = S ^ 3 - b * t ^ 3 := by linear_combination -S3
  generalize hJ : c + d * t ^ 3 = J at *
  generalize hM : q * t + -1 * S = M at *
  generalize hN : q ^ 2 * t ^ 2 + q * t * S + S ^ 2 = N at *
  have key : a * q * c * M + a * d * t ^ 2 * S ^ 2 + c * (q * S ^ 2 - b * t ^ 2) * N = 2 * a * c * q ^ 2 * t := by
    rw [ed, ea, ← hM, ← hN]
    ring
  have T1 : -1 * ((4 * 3⁻¹ * (N * (S ^ 2)⁻¹))⁻¹ * ((2 * q * 1 * S⁻¹ + 2 * q * t * (-(b * t ^ 2 * (S ^ 2)⁻¹) / S ^ 2)) * s⁻¹)) * (s * c * q ^ 2)⁻¹ =
      -a * (2 * c * q * S ^ 2 * N)⁻¹ := by
    rw [ea]
    field_simp
    linear_combination 4 * (S ^ 3 - b * t ^ 3) * hs
  have eJ : J = -(c * (M * N)) / a := by rw [eq_div_iff a0]; linear_combination e
  rw [T1, eJ]
  clear T1 eJ e ea ed
  field_simp
  linear_combination -6 * key

/-- The antiderivative of `1 / ((a + b x³)^(1/3) (c + d x³))`, with `q³ = (b c - a d)/c`. -/
theorem hasDerivAt_complex_cubic_binomial_one_third {a b c d q s t : ℂ} (hu : a + b * t ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3)
    (hq : q ^ 3 * c = b * c - a * d) (q0 : q ≠ 0) (a0 : a ≠ 0) (c0 : c ≠ 0)
    (h1 : 1 + ((1 + 2 * q * t * ((a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 ∈ Complex.slitPlane) (h2 : c + d * t ^ 3 ∈ Complex.slitPlane)
    (h3 : q * t + -1 * (a + b * t ^ 3) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => ComplexFunctions.arctan ((1 + 2 * q * v * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) * (s * c * q)⁻¹ +
        Complex.log (c + d * v ^ 3) * (6 * c * q)⁻¹ + -1 * Complex.log (q * v + -1 * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) * (2 * c * q)⁻¹)
      (((a + b * t ^ 3) ^ (3⁻¹ : ℂ) * (c + d * t ^ 3))⁻¹) t := by
  obtain ⟨S3, S0, dS⟩ := complex_cube_root_of_cubic_binomial hu
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have dJ : HasDerivAt (fun v : ℂ => c + d * v ^ 3) (d * (3 * t ^ 2)) t := by simpa using (((hasDerivAt_id' t).fun_pow 3).const_mul d).const_add c
  have dA := ((Toolkit.ArctanDerivativeLaws.complex_away_from_log_cut HeadInterpretation.none).arctan _ h1).comp t
    (((((hasDerivAt_id' t).const_mul (2 * q)).fun_mul (dS.fun_inv S0)).const_add 1).mul_const s⁻¹)
  have dW := (Complex.hasDerivAt_log h2).comp t dJ
  have dL := (Complex.hasDerivAt_log h3).comp t (((hasDerivAt_id' t).const_mul q).fun_add (dS.const_mul (-1)))
  refine (((dA.mul_const (s * c * q)⁻¹).add (dW.mul_const (6 * c * q)⁻¹)).add
    ((dL.const_mul (-1)).mul_const (2 * c * q)⁻¹)).congr_deriv ?_
  have j0 := Complex.slitPlane_ne_zero h2
  have m0 := Complex.slitPlane_ne_zero h3
  have n0 := Complex.slitPlane_ne_zero h1
  rw [cube_root_arctangent_square hs S0] at n0 ⊢
  generalize (a + b * t ^ 3) ^ (3⁻¹ : ℂ) = S at *
  have e : a * (c + d * t ^ 3) = -(c * ((q * t + -1 * S) * (q ^ 2 * t ^ 2 + q * t * S + S ^ 2))) := by linear_combination -c * S3 + t ^ 3 * hq
  have ed : a * d = b * c - q ^ 3 * c := by linear_combination hq
  have n1 := left_ne_zero_of_mul (right_ne_zero_of_mul n0)
  have ea : a = S ^ 3 - b * t ^ 3 := by linear_combination -S3
  generalize hJ : c + d * t ^ 3 = J at *
  generalize hM : q * t + -1 * S = M at *
  generalize hN : q ^ 2 * t ^ 2 + q * t * S + S ^ 2 = N at *
  have key : a * q * c * M - a * d * t ^ 2 * S ^ 2 - c * (q * S ^ 2 - b * t ^ 2) * N = -(2 * a * c * q * S) := by
    rw [ed, ea, ← hM, ← hN]
    ring
  have T1 : (4 * 3⁻¹ * (N * (S ^ 2)⁻¹))⁻¹ * ((2 * q * 1 * S⁻¹ + 2 * q * t * (-(b * t ^ 2 * (S ^ 2)⁻¹) / S ^ 2)) * s⁻¹) * (s * c * q)⁻¹ =
      a * (2 * c * S ^ 2 * N)⁻¹ := by
    rw [ea]
    field_simp
    linear_combination -4 * (S ^ 3 - b * t ^ 3) * hs
  have eJ : J = -(c * (M * N)) / a := by rw [eq_div_iff a0]; linear_combination e
  rw [T1, eJ]
  clear T1 eJ e ea ed
  field_simp
  linear_combination 6 * key

/-- The listed expressions of the antiderivative vary. -/
theorem cubic_binomial_two_thirds_varies {a b c d q s t : ℂ} (hs : s ^ 2 = 3) (q0 : q ≠ 0) (a0 : a ≠ 0) (d0 : d ≠ 0)
    (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 3 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + ((1 + 2 * q * v * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2) ∧
      HasNonzeroDerivativeNear t (fun v => c + d * v ^ 3) ∧
      HasNonzeroDerivativeNear t fun v => q * v + -1 * (a + b * v ^ 3) ^ (3⁻¹ : ℂ) := by
  have hS : HasNonzeroDerivativeNear t (fun v => v) := ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩
  have hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => v) v := .of_forall fun v => by fun_prop
  have P1 := hS.eventually_eval_ne_zero hd .X 1 (by simp)
  have P2 := hS.eventually_eval_ne_zero hd (.C a + .C (b + 8 * q ^ 3) * .X ^ 3) 0 (by simp [a0])
  have P3 := hS.eventually_eval_ne_zero hd (.C (q ^ 3) * (.C a + .C b * .X ^ 3) ^ 2 - .C (b ^ 3) * .X ^ 6) 0 (by simp [a0, q0])
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at P1 P2 P3
  have hn := nhdsWithin_le_nhds (s := {t}ᶜ) hu
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  refine ⟨⟨fun v => 4 * 3⁻¹ * (((a + b * v ^ 3) ^ (3⁻¹ : ℂ) + 2 * q * v) * (q * a) * (((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 5)⁻¹), ?_⟩, ⟨fun v => d * (3 * v ^ 2), ?_⟩, ⟨fun v => (q * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 2 - b * v ^ 2) * (((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 2)⁻¹, ?_⟩⟩
  · filter_upwards [hn, P2] with v hv h
    obtain ⟨S3, S0, dS⟩ := complex_cube_root_of_cubic_binomial hv
    refine ⟨((((((hasDerivAt_id' v).const_mul (2 * q)).fun_mul (dS.fun_inv S0)).const_add 1).mul_const s⁻¹).fun_pow 2 |>.const_add 1).congr_deriv ?_, ?_⟩
    · generalize (a + b * v ^ 3) ^ (3⁻¹ : ℂ) = S at *
      obtain rfl : a = S ^ 3 - b * v ^ 3 := by linear_combination -S3
      push_cast
      field_simp
      rw [hs]
      ring
    · generalize (a + b * v ^ 3) ^ (3⁻¹ : ℂ) = S at *
      refine mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (fun e => h ?_) (mul_ne_zero q0 a0)) (inv_ne_zero (pow_ne_zero 5 S0)))
      linear_combination -S3 + (S ^ 2 - 2 * q * v * S + 4 * q ^ 2 * v ^ 2) * e
  · filter_upwards [P1] with v h
    exact ⟨by simpa using (((hasDerivAt_id' v).fun_pow 3).const_mul d).const_add c, mul_ne_zero d0 (mul_ne_zero three_ne_zero (pow_ne_zero 2 h))⟩
  · filter_upwards [hn, P3] with v hv h
    obtain ⟨S3, S0, dS⟩ := complex_cube_root_of_cubic_binomial hv
    refine ⟨(((hasDerivAt_id' v).const_mul q).fun_add (dS.const_mul (-1))).congr_deriv ?_, mul_ne_zero (fun e => h ?_) (inv_ne_zero (pow_ne_zero 2 S0))⟩
    · generalize (a + b * v ^ 3) ^ (3⁻¹ : ℂ) = S at *
      field_simp
      ring
    · rw [← S3]
      linear_combination ((q * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 2) ^ 2 + q * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 2 * (b * v ^ 2) + (b * v ^ 2) ^ 2) * e

end OSR.Toolkit
