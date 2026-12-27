module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.ComplexCubicBinomialCubeRoot
import OSR.Toolkit.ExcludedPoints

/-!
# The antiderivatives of linear fractions over cube roots of cubic binomials over ℂ

`1/((c + d x) (a + b x³)^(1/3))` for `b c³ + a d³ = 0`, and `(e + f x)/((c + d x) (a + b x³)^(1/3))` for `d e + c f = 0` and
`1/((c + d x) (a + b x³)^(2/3))` for `2 b c³ = a d³`, with `q³ = b`, off the cuts of the logarithms and the inverse tangents. Each is a combination of
`arctan((1 + 2 z/P)/√3)` and `ln(z - P)` for a linear function `z` and a multiple `P` of the cube root, for which `z³ - P³` factors.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The derivatives of the inverse tangent and the logarithm for `z = A + B x` and `P = m (a + b x³)^(1/3)`. -/
theorem hasDerivAt_linear_and_cubic_root {a b A B m s t : ℂ} (hu : a + b * t ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3) (m0 : m ≠ 0)
    (h1 : 1 + ((1 + 2 * (A + B * t) * (m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h3 : A + B * t - m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    (A + B * t) ^ 2 + (A + B * t) * (m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) + (m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) ^ 2 ≠ 0 ∧
    HasDerivAt (fun v => ComplexFunctions.arctan ((1 + 2 * (A + B * v) * (m * (a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹))
      (s * m * (B * a - A * b * t ^ 2) * (((a + b * t ^ 3) ^ (3⁻¹ : ℂ)) ^ 2)⁻¹ *
        (2 * ((A + B * t) ^ 2 + (A + B * t) * (m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) + (m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) ^ 2))⁻¹) t ∧
    HasDerivAt (fun v => Complex.log (A + B * v - m * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)))
      ((B - m * (b * t ^ 2 * (((a + b * t ^ 3) ^ (3⁻¹ : ℂ)) ^ 2)⁻¹)) * (A + B * t - m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) t := by
  obtain ⟨S3, S0, dS⟩ := complex_cube_root_of_cubic_binomial hu
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have dz : HasDerivAt (fun v : ℂ => A + B * v) B t := by simpa using ((hasDerivAt_id' t).const_mul B).const_add A
  have P0 := mul_ne_zero m0 S0
  have dA := ((Toolkit.ArctanDerivativeLaws.complex_away_from_log_cut HeadInterpretation.none).arctan _ h1).comp t
    ((((dz.const_mul 2).fun_mul ((dS.const_mul m).fun_inv P0)).const_add 1).mul_const s⁻¹)
  have dL := (Complex.hasDerivAt_log h3).comp t (dz.fun_sub (dS.const_mul m))
  have n0 := Complex.slitPlane_ne_zero h1
  have e1 : 1 + ((1 + 2 * (A + B * t) * (m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 =
      4 * ((A + B * t) ^ 2 + (A + B * t) * (m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) + (m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) ^ 2) * (3 * (m * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, hs]
    clear dA dL dS dz n0 h1 h3 P0 S3
    generalize (a + b * t ^ 3) ^ (3⁻¹ : ℂ) = S at *
    field_simp
    ring
  rw [e1] at n0
  have N0 := right_ne_zero_of_mul (left_ne_zero_of_mul n0)
  refine ⟨N0, dA.congr_deriv ?_, dL.congr_deriv (mul_comm _ _)⟩
  rw [e1]
  clear dA dL dz dS h1 h3 n0 e1
  generalize (a + b * t ^ 3) ^ (3⁻¹ : ℂ) = S at *
  obtain rfl : a = S ^ 3 - b * t ^ 3 := by linear_combination -S3
  generalize (A + B * t) ^ 2 + (A + B * t) * (m * S) + (m * S) ^ 2 = N at *
  field_simp
  rw [hs]
  ring

/-- The listed expressions for `z = A + B x` and `P = m (a + b x³)^(1/3)` vary. -/
theorem linear_and_cubic_root_vary {a b A B m s t : ℂ} (hs : s ^ 2 = 3) (m0 : m ≠ 0) (a0 : a ≠ 0) (B0 : B ≠ 0) (hA : m ^ 3 * a + 8 * A ^ 3 ≠ 0)
    (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 3 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + ((1 + 2 * (A + B * v) * (m * (a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2) ∧
      HasNonzeroDerivativeNear t fun v => A + B * v - m * (a + b * v ^ 3) ^ (3⁻¹ : ℂ) := by
  have hS : HasNonzeroDerivativeNear t (fun v => v) := .var t
  have hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v : ℂ => v) v := .of_forall fun v => differentiableAt_id
  have P1 := hS.eventually_eval_ne_zero hd (.C (m ^ 3) * (.C a + .C b * .X ^ 3) + .C 8 * (.C A + .C B * .X) ^ 3) 0 (by simpa using hA)
  have P2 := hS.eventually_eval_ne_zero hd (.C (B * a) - .C (A * b) * .X ^ 2) 0 (by simp [a0, B0])
  have P3 := hS.eventually_eval_ne_zero hd (.C (B ^ 3) * (.C a + .C b * .X ^ 3) ^ 2 - .C ((m * b) ^ 3) * .X ^ 6) 0 (by simp [a0, B0])
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at P1 P2 P3
  have hn := nhdsWithin_le_nhds (s := {t}ᶜ) hu
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have dz (v : ℂ) : HasDerivAt (fun v : ℂ => A + B * v) B v := by simpa using ((hasDerivAt_id' v).const_mul B).const_add A
  refine ⟨⟨fun v => 4 * 3⁻¹ * ((m * (a + b * v ^ 3) ^ (3⁻¹ : ℂ) + 2 * (A + B * v)) * (B * a - A * b * v ^ 2)) * (m ^ 2 * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 5)⁻¹, ?_⟩,
    ⟨fun v => (B * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 2 - m * b * v ^ 2) * (((a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ^ 2)⁻¹, ?_⟩⟩
  · filter_upwards [hn, P1, P2] with v hv h1 h2
    obtain ⟨S3, S0, dS⟩ := complex_cube_root_of_cubic_binomial hv
    refine ⟨((((((dz v).const_mul 2).fun_mul ((dS.const_mul m).fun_inv (mul_ne_zero m0 S0))).const_add 1).mul_const s⁻¹).fun_pow 2 |>.const_add 1).congr_deriv ?_, ?_⟩
    · clear dS h1 h2 hA
      generalize (a + b * v ^ 3) ^ (3⁻¹ : ℂ) = S at *
      obtain rfl : a = S ^ 3 - b * v ^ 3 := by linear_combination -S3
      push_cast
      field_simp
      rw [hs]
      ring
    · clear dS
      generalize (a + b * v ^ 3) ^ (3⁻¹ : ℂ) = S at *
      refine mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (fun e => h1 ?_) h2)) (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 m0) (pow_ne_zero 5 S0)))
      linear_combination -m ^ 3 * S3 + ((m * S) ^ 2 - 2 * (A + B * v) * (m * S) + 4 * (A + B * v) ^ 2) * e
  · filter_upwards [hn, P3] with v hv h
    obtain ⟨S3, S0, dS⟩ := complex_cube_root_of_cubic_binomial hv
    refine ⟨((dz v).fun_sub (dS.const_mul m)).congr_deriv ?_, mul_ne_zero (fun e => h ?_) (inv_ne_zero (pow_ne_zero 2 S0))⟩
    · generalize (a + b * v ^ 3) ^ (3⁻¹ : ℂ) = S at *
      field_simp
    · rw [← S3]
      generalize (a + b * v ^ 3) ^ (3⁻¹ : ℂ) = S at *
      linear_combination ((B * S ^ 2) ^ 2 + B * S ^ 2 * (m * b * v ^ 2) + (m * b * v ^ 2) ^ 2) * e

/-- The slopes of the logarithm and the inverse tangent over the same denominator. -/
theorem inverses_of_cube_factors {z P E : ℂ} (h : z ^ 3 - P ^ 3 = E) (E0 : E ≠ 0) :
    (z ^ 2 + z * P + P ^ 2)⁻¹ = (z - P) * E⁻¹ ∧ (z - P)⁻¹ = (z ^ 2 + z * P + P ^ 2) * E⁻¹ := by
  have e : (z - P) * (z ^ 2 + z * P + P ^ 2) = E := by rw [← h]; ring
  have h1 : z - P ≠ 0 := fun h0 => E0 (by rw [← e, h0, zero_mul])
  have h2 : z ^ 2 + z * P + P ^ 2 ≠ 0 := fun h0 => E0 (by rw [← e, h0, mul_zero])
  constructor
  · rw [← e, mul_inv, mul_inv_cancel_left₀ h1]
  · rw [← e, mul_inv, mul_comm (z - P)⁻¹, mul_inv_cancel_left₀ h2]

variable {a b c d e f q s t : ℂ}

/-- The antiderivative of `(e + f x)/((c + d x) (a + b x³)^(1/3))` for `d e + c f = 0` and `2 b c³ = a d³`. -/
theorem hasDerivAt_complex_linear_quotient_cubic_root (hu : a + b * t ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3) (hq : q ^ 3 = b) (h : 2 * b * c ^ 3 = a * d ^ 3)
    (he : d * e + c * f = 0) (q0 : q ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (h1 : 1 + ((1 + 2 * q * (2 * c + d * t) * (d * (a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 ∈ Complex.slitPlane) (h2 : c + d * t ∈ Complex.slitPlane)
    (h3 : q * (2 * c + d * t) + -1 * d * (a + b * t ^ 3) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => s * f * ComplexFunctions.arctan ((1 + 2 * q * (2 * c + d * v) * (d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) * (q * d)⁻¹ +
        f * Complex.log (c + d * v) * (q * d)⁻¹ + -1 * 3 * f * Complex.log (q * (2 * c + d * v) + -1 * d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) * (2 * q * d)⁻¹)
      ((e + f * t) * ((c + d * t) * (a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) t := by
  have e1 (v S : ℂ) : 1 + 2 * q * (2 * c + d * v) * (d * S)⁻¹ = 1 + 2 * (2 * q * c + q * d * v) * (d * S)⁻¹ := by ring
  have e2 (v S : ℂ) : q * (2 * c + d * v) + -1 * d * S = 2 * q * c + q * d * v - d * S := by ring
  simp only [e1, e2] at h1 h3 ⊢
  obtain ⟨S3, S0, -⟩ := complex_cube_root_of_cubic_binomial hu
  obtain ⟨-, dA, dL⟩ := hasDerivAt_linear_and_cubic_root hu hs d0 h1 h3
  have dl : HasDerivAt (fun v : ℂ => c + d * v) d t := by simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have l0 := Complex.slitPlane_ne_zero h2
  refine ((((dA.const_mul (s * f)).mul_const (q * d)⁻¹).fun_add (((dl.clog h2).const_mul f).mul_const (q * d)⁻¹)).fun_add
    ((dL.const_mul (-1 * 3 * f)).mul_const (2 * q * d)⁻¹)).congr_deriv ?_
  obtain ⟨i1, i2⟩ := inverses_of_cube_factors (z := 2 * q * c + q * d * t) (P := d * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) (E := 6 * q ^ 3 * c * (c + d * t) ^ 2)
    (by rw [mul_pow d, S3]; linear_combination (8 * c ^ 3 + 12 * c ^ 2 * (d * t) + 6 * c * (d * t) ^ 2 + d ^ 3 * t ^ 3 - 6 * c * (c + d * t) ^ 2) * hq + h)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 q0)) c0) (pow_ne_zero 2 l0))
  rw [mul_inv 2, i1, i2]
  clear dA dL dl h1 h2 h3 i1 i2 e1 e2
  generalize (a + b * t ^ 3) ^ (3⁻¹ : ℂ) = S at *
  subst hq
  obtain rfl : e = -(c * f) * d⁻¹ := by field_simp; linear_combination he
  obtain rfl : a = 2 * q ^ 3 * c ^ 3 * (d ^ 3)⁻¹ := by field_simp; linear_combination -h
  field_simp at S3 ⊢
  linear_combination 2 * c * f * q ^ 3 * (c ^ 2 - d ^ 2 * t ^ 2) * (q * (2 * c + d * t) - S * d) * hs - 3 * f * (q * (2 * c + d * t) + S * d) * S3

/-- The antiderivative of `1/((c + d x) (a + b x³)^(2/3))` for `2 b c³ = a d³`. -/
theorem hasDerivAt_complex_linear_reciprocal_cubic_two_thirds (hu : a + b * t ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3) (hq : q ^ 3 = b) (h : 2 * b * c ^ 3 = a * d ^ 3)
    (q0 : q ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (h1 : 1 + ((1 + 2 * q * t * ((a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : 1 + ((1 + 2 * q * (2 * c + d * t) * (d * (a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 ∈ Complex.slitPlane) (h3 : c + d * t ∈ Complex.slitPlane)
    (h4 : q * t + -1 * (a + b * t ^ 3) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) (h5 : q * (2 * c + d * t) + -1 * d * (a + b * t ^ 3) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -1 * d * ComplexFunctions.arctan ((1 + 2 * q * v * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) * (2 * s * q ^ 2 * c ^ 2)⁻¹ +
        s * d * ComplexFunctions.arctan ((1 + 2 * q * (2 * c + d * v) * (d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) * (2 * q ^ 2 * c ^ 2)⁻¹ +
        -1 * d * Complex.log (c + d * v) * (2 * q ^ 2 * c ^ 2)⁻¹ + -1 * d * Complex.log (q * v + -1 * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) * (4 * q ^ 2 * c ^ 2)⁻¹ +
        3 * d * Complex.log (q * (2 * c + d * v) + -1 * d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) * (4 * q ^ 2 * c ^ 2)⁻¹)
      ((c + d * t) * ((a + b * t ^ 3) ^ (3⁻¹ : ℂ)) ^ 2)⁻¹ t := by
  have e1 (v S : ℂ) : 1 + 2 * q * (2 * c + d * v) * (d * S)⁻¹ = 1 + 2 * (2 * q * c + q * d * v) * (d * S)⁻¹ := by ring
  have e2 (v S : ℂ) : q * (2 * c + d * v) + -1 * d * S = 2 * q * c + q * d * v - d * S := by ring
  have e3 (v S : ℂ) : 1 + 2 * q * v * S⁻¹ = 1 + 2 * (0 + q * v) * (1 * S)⁻¹ := by rw [one_mul, zero_add, mul_assoc 2 q v]
  have e4 (v S : ℂ) : q * v + -1 * S = 0 + q * v - 1 * S := by ring
  simp only [e1, e2, e3, e4] at h1 h2 h4 h5 ⊢
  obtain ⟨S3, S0, -⟩ := complex_cube_root_of_cubic_binomial hu
  obtain ⟨-, dA, dL⟩ := hasDerivAt_linear_and_cubic_root hu hs d0 h2 h5
  obtain ⟨-, dA', dL'⟩ := hasDerivAt_linear_and_cubic_root hu hs one_ne_zero h1 h4
  have dl : HasDerivAt (fun v : ℂ => c + d * v) d t := by simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have l0 := Complex.slitPlane_ne_zero h3
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  refine (((((dA'.const_mul (-1 * d)).mul_const (2 * s * q ^ 2 * c ^ 2)⁻¹).fun_add ((dA.const_mul (s * d)).mul_const (2 * q ^ 2 * c ^ 2)⁻¹)).fun_add
    (((dl.clog h3).const_mul (-1 * d)).mul_const (2 * q ^ 2 * c ^ 2)⁻¹)).fun_add ((dL'.const_mul (-1 * d)).mul_const (4 * q ^ 2 * c ^ 2)⁻¹)).fun_add
    ((dL.const_mul (3 * d)).mul_const (4 * q ^ 2 * c ^ 2)⁻¹) |>.congr_deriv ?_
  obtain ⟨i1, i2⟩ := inverses_of_cube_factors (z := 2 * q * c + q * d * t) (P := d * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) (E := 6 * q ^ 3 * c * (c + d * t) ^ 2)
    (by rw [mul_pow d, S3]; linear_combination (8 * c ^ 3 + 12 * c ^ 2 * (d * t) + 6 * c * (d * t) ^ 2 + d ^ 3 * t ^ 3 - 6 * c * (c + d * t) ^ 2) * hq + h)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 q0)) c0) (pow_ne_zero 2 l0))
  obtain ⟨i3, i4⟩ := inverses_of_cube_factors (z := 0 + q * t) (P := 1 * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) (E := -(2 * q ^ 3 * c ^ 3 * (d ^ 3)⁻¹))
    (by rw [one_mul, S3]; field_simp; linear_combination (t ^ 3 * d ^ 3 + 2 * c ^ 3) * hq + h)
    (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 q0)) (pow_ne_zero 3 c0)) (inv_ne_zero (pow_ne_zero 3 d0))))
  rw [mul_inv 2, mul_inv 2 (_ + _), i1, i2, i3, i4]
  clear dA dL dA' dL' dl h1 h2 h3 h4 h5 i1 i2 i3 i4 e1 e2 e3 e4
  generalize (a + b * t ^ 3) ^ (3⁻¹ : ℂ) = S at *
  subst hq
  obtain rfl : a = 2 * q ^ 3 * c ^ 3 * (d ^ 3)⁻¹ := by field_simp; linear_combination -h
  field_simp at S3 ⊢
  linear_combination (-16 * c ^ 3 * d ^ 3 * q ^ 4 * t ^ 3 - 32 * c ^ 4 * d ^ 2 * q ^ 4 * t ^ 2 + 16 * (S * d) * c ^ 3 * d ^ 2 * q ^ 3 * t ^ 2 + 16 * c ^ 5 * d * q ^ 4 * t + 32 * c ^ 6 * q ^ 4 - 16 * (S * d) * c ^ 5 * q ^ 3) * hs + (24 * d ^ 3 * q * t ^ 3 + 48 * c * d ^ 2 * q * t ^ 2 + 24 * (S * d) * d ^ 2 * t ^ 2 + 48 * c ^ 2 * d * q * t + 48 * (S * d) * c * d * t + 48 * c ^ 3 * q + 48 * (S * d) * c ^ 2) * S3

/-- The antiderivative of `1/((c + d x) (a + b x³)^(1/3))` for `b c³ + a d³ = 0`, with `k³ = 2`. -/
theorem hasDerivAt_complex_linear_reciprocal_cubic_root {k : ℂ} (hu : a + b * t ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3) (hq : q ^ 3 = b) (hk : k ^ 3 = 2)
    (h : b * c ^ 3 + a * d ^ 3 = 0) (q0 : q ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (h1 : 1 + ((1 + -1 * k * q * (c + -1 * d * t) * (d * (a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : (c + d * t) ^ 2 * (c + -1 * d * t) ∈ Complex.slitPlane)
    (h3 : q * (c + -1 * d * t) + k ^ 2 * d * (a + b * t ^ 3) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => s * ComplexFunctions.arctan ((1 + -1 * k * q * (c + -1 * d * v) * (d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) * (2 * k * q * c)⁻¹ +
        Complex.log ((c + d * v) ^ 2 * (c + -1 * d * v)) * (4 * k * q * c)⁻¹ +
        -1 * 3 * Complex.log (q * (c + -1 * d * v) + k ^ 2 * d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) * (4 * k * q * c)⁻¹)
      ((c + d * t) * (a + b * t ^ 3) ^ (3⁻¹ : ℂ))⁻¹ t := by
  have k0 : k ≠ 0 := by rintro rfl; norm_num at hk
  have hk2 : (k ^ 2)⁻¹ = k * 2⁻¹ := by field_simp; linear_combination -hk
  have e1 (v S : ℂ) : 1 + -1 * k * q * (c + -1 * d * v) * (d * S)⁻¹ = 1 + 2 * (q * c + -(q * d) * v) * (-(k ^ 2 * d) * S)⁻¹ := by
    rw [show -(k ^ 2 * d) * S = -(k ^ 2 * (d * S)) by ring, inv_neg, mul_inv (k ^ 2), hk2]; ring
  have e2 (v S : ℂ) : q * (c + -1 * d * v) + k ^ 2 * d * S = q * c + -(q * d) * v - -(k ^ 2 * d) * S := by ring
  simp only [e1, e2] at h1 h3 ⊢
  obtain ⟨S3, S0, -⟩ := complex_cube_root_of_cubic_binomial hu
  obtain ⟨-, dA, dL⟩ := hasDerivAt_linear_and_cubic_root hu hs (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 k0) d0)) h1 h3
  have dl : HasDerivAt (fun v : ℂ => c + d * v) d t := by simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have dl' : HasDerivAt (fun v : ℂ => c + -1 * d * v) (-1 * d) t := by simpa using ((hasDerivAt_id' t).const_mul (-1 * d)).const_add c
  have p0 := Complex.slitPlane_ne_zero h2
  have l0 : c + d * t ≠ 0 := fun h0 => p0 (by rw [h0]; ring)
  have l1 := right_ne_zero_of_mul p0
  have l2 : c + -(d * t) ≠ 0 := by rwa [mul_assoc, neg_one_mul] at l1
  refine ((((dA.const_mul s).mul_const (2 * k * q * c)⁻¹).fun_add ((((dl.fun_pow 2).fun_mul dl').clog h2).mul_const (4 * k * q * c)⁻¹)).fun_add
    ((dL.const_mul (-1 * 3)).mul_const (4 * k * q * c)⁻¹)).congr_deriv ?_
  obtain ⟨i1, i2⟩ := inverses_of_cube_factors (z := q * c + -(q * d) * t) (P := -(k ^ 2 * d) * (a + b * t ^ 3) ^ (3⁻¹ : ℂ)) (E := -(3 * q ^ 3 * (c + -1 * d * t) * (c + d * t) ^ 2))
    (by rw [mul_pow (-_), S3]; linear_combination ((c - d * t) ^ 3 + 3 * (c - d * t) * (c + d * t) ^ 2) * hq + (a + b * t ^ 3) * d ^ 3 * (k ^ 3 + 2) * hk + 4 * h)
    (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 3 q0)) l1) (pow_ne_zero 2 l0)))
  rw [mul_inv 2, i1, i2]
  clear dA dL dl dl' h1 h2 h3 i1 i2 e1 e2 hk2
  generalize (a + b * t ^ 3) ^ (3⁻¹ : ℂ) = S at *
  subst hq
  obtain rfl : a = -(q ^ 3 * c ^ 3 * (d ^ 3)⁻¹) := by field_simp; linear_combination h
  push_cast
  field_simp at S3 ⊢
  linear_combination (-4 * (S * d) * c * d ^ 2 * k ^ 4 * q ^ 3 * t ^ 2 + 4 * c * d ^ 3 * k ^ 2 * q ^ 4 * t ^ 3 - 4 * c ^ 2 * d ^ 2 * k ^ 2 * q ^ 4 * t ^ 2 + 4 * (S * d) * c ^ 3 * k ^ 4 * q ^ 3 - 4 * c ^ 3 * d * k ^ 2 * q ^ 4 * t + 4 * c ^ 4 * k ^ 2 * q ^ 4) * hs + (-12 * (S * d) * k ^ 4 - 12 * d * k ^ 2 * q * t + 12 * c * k ^ 2 * q) * S3 + (12 * (S * d) ^ 2 * d ^ 2 * k ^ 3 * q ^ 2 * t ^ 2 - 24 * (S * d) * c * d ^ 2 * k * q ^ 3 * t ^ 2 + 24 * (S * d) * c ^ 3 * k * q ^ 3 + 24 * (S * d) ^ 2 * d ^ 2 * q ^ 2 * t ^ 2) * hk

/-- The listed expressions of the rules for `2 b c³ = a d³` vary. -/
theorem linear_quotient_cubic_root_varies (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3) (hq : q ^ 3 = b) (h : 2 * b * c ^ 3 = a * d ^ 3)
    (q0 : q ≠ 0) (a0 : a ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) :
    HasNonzeroDerivativeNear t (fun v => 1 + ((1 + 2 * q * (2 * c + d * v) * (d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2) ∧
      HasNonzeroDerivativeNear t (fun v => c + d * v) ∧
      HasNonzeroDerivativeNear t (fun v => q * (2 * c + d * v) + -1 * d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) ∧
      HasNonzeroDerivativeNear t (fun v => 1 + ((1 + 2 * q * v * ((a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2) ∧
      HasNonzeroDerivativeNear t (fun v => q * v + -1 * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) := by
  have b0 : b ≠ 0 := by rw [← hq]; exact pow_ne_zero 3 q0
  obtain ⟨V1, V2⟩ := linear_and_cubic_root_vary (A := 2 * q * c) (B := q * d) (m := d) hs d0 a0 (mul_ne_zero q0 d0)
    (by rw [show d ^ 3 * a + 8 * (2 * q * c) ^ 3 = 66 * (b * c ^ 3) by linear_combination -h + 64 * c ^ 3 * hq]
        exact mul_ne_zero (by norm_num) (mul_ne_zero b0 (pow_ne_zero 3 c0))) hu
  obtain ⟨V3, V4⟩ := linear_and_cubic_root_vary (A := 0) (B := q) (m := 1) hs one_ne_zero a0 q0 (by simpa using a0) hu
  refine ⟨V1.congr fun v => ?_, ⟨fun _ => d, .of_forall fun v => ⟨by simpa using ((hasDerivAt_id' v).const_mul d).const_add c, d0⟩⟩, V2.congr fun v => ?_, V3.congr fun v => ?_,
    V4.congr fun v => ?_⟩
  · rw [show 2 * q * (2 * c + d * v) = 2 * (2 * q * c + q * d * v) by ring]
  · ring
  · rw [one_mul, zero_add, mul_assoc 2 q v]
  · ring

/-- The listed expressions of the rule for `b c³ + a d³ = 0` vary. -/
theorem linear_reciprocal_cubic_root_varies {k : ℂ} (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 3 ∈ Complex.slitPlane) (hs : s ^ 2 = 3) (hq : q ^ 3 = b) (hk : k ^ 3 = 2)
    (h : b * c ^ 3 + a * d ^ 3 = 0) (q0 : q ≠ 0) (a0 : a ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) :
    HasNonzeroDerivativeNear t (fun v => 1 + ((1 + -1 * k * q * (c + -1 * d * v) * (d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ))⁻¹) * s⁻¹) ^ 2) ∧
      HasNonzeroDerivativeNear t (fun v => (c + d * v) ^ 2 * (c + -1 * d * v)) ∧
      HasNonzeroDerivativeNear t (fun v => q * (c + -1 * d * v) + k ^ 2 * d * (a + b * v ^ 3) ^ (3⁻¹ : ℂ)) := by
  have b0 : b ≠ 0 := by rw [← hq]; exact pow_ne_zero 3 q0
  have k0 : k ≠ 0 := by rintro rfl; norm_num at hk
  have hk2 : (k ^ 2)⁻¹ = k * 2⁻¹ := by field_simp; linear_combination -hk
  obtain ⟨V1, V2⟩ := linear_and_cubic_root_vary (A := q * c) (B := -(q * d)) (m := -(k ^ 2 * d)) hs (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 k0) d0)) a0
    (neg_ne_zero.2 (mul_ne_zero q0 d0))
    (by rw [show (-(k ^ 2 * d)) ^ 3 * a + 8 * (q * c) ^ 3 = 12 * (b * c ^ 3) by linear_combination -4 * h + 8 * c ^ 3 * hq - (k ^ 3 + 2) * d ^ 3 * a * hk]
        exact mul_ne_zero (by norm_num) (mul_ne_zero b0 (pow_ne_zero 3 c0))) hu
  refine ⟨V1.congr fun v => ?_, ⟨fun v => d * ((c + d * v) * (c + -3 * d * v)), ?_⟩, V2.congr fun v => by ring⟩
  · generalize (a + b * v ^ 3) ^ (3⁻¹ : ℂ) = S
    rw [show -(k ^ 2 * d) * S = -(k ^ 2 * (d * S)) by ring, inv_neg, mul_inv (k ^ 2), hk2]
    ring
  · filter_upwards [eventually_ne_zero_linear c d0 t, eventually_ne_zero_linear c (mul_ne_zero (by norm_num : (-3 : ℂ) ≠ 0) d0) t] with v h1 h2
    refine ⟨?_, mul_ne_zero d0 (mul_ne_zero h1 h2)⟩
    have d1 : HasDerivAt (fun v : ℂ => c + d * v) d v := by simpa using ((hasDerivAt_id' v).const_mul d).const_add c
    have d2 : HasDerivAt (fun v : ℂ => c + -1 * d * v) (-1 * d) v := by simpa using ((hasDerivAt_id' v).const_mul (-1 * d)).const_add c
    refine ((d1.fun_pow 2).fun_mul d2).congr_deriv ?_
    push_cast
    ring

/-- The powers `4/3` and `7/3` of 2. -/
theorem two_cpow_four_thirds_and_seven_thirds : (2 : ℂ) ^ (4 * 3⁻¹ : ℂ) = 2 * 2 ^ (3⁻¹ : ℂ) ∧ (2 : ℂ) ^ (7 * 3⁻¹ : ℂ) = 4 * 2 ^ (3⁻¹ : ℂ) := by
  have h : ((2 : ℂ) ^ (3⁻¹ : ℂ)) ^ 3 = 2 := Complex.cpow_ofNat_inv_pow _ 3
  constructor
  · rw [show (2 : ℂ) ^ (4 * 3⁻¹ : ℂ) = (2 ^ (3⁻¹ : ℂ)) ^ 4 from Complex.cpow_nat_mul 2 4 3⁻¹]
    linear_combination (2 : ℂ) ^ (3⁻¹ : ℂ) * h
  · rw [show (2 : ℂ) ^ (7 * 3⁻¹ : ℂ) = (2 ^ (3⁻¹ : ℂ)) ^ 7 from Complex.cpow_nat_mul 2 7 3⁻¹]
    linear_combination (2 : ℂ) ^ (3⁻¹ : ℂ) * (((2 : ℂ) ^ (3⁻¹ : ℂ)) ^ 3 + 2) * h

end OSR.Toolkit
