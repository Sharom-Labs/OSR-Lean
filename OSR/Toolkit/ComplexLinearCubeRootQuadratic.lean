module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.ComplexCubeRootQuotient
import OSR.Toolkit.ExcludedPoints

/-!
# The antiderivative of `1/((c + d x) (a + b x²)^(1/3))` over ℂ

For `b c² = 3 a d²`, off the cuts of the two logarithms and of the inverse tangent. With `P = c k (a + b x²)^(1/3)` for `k³ c² = 6 b² d²` and
`N = b (c - d x)`, the sum of cubes `P³ = N³ + b³ (c + d x)³` makes it elementary.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The cube of the scaled cube root is a sum of two cubes, and its derivative. -/
theorem linear_cube_root_cubes {K : Type} [Field K] [CharZero K] {a b c d k w w' v : K} (h : b * c ^ 2 = 3 * a * d ^ 2) (hk : k ^ 3 * c ^ 2 = 6 * b ^ 2 * d ^ 2)
    (hw : w ^ 3 = a + b * v ^ 2) (hw' : 3 * w ^ 2 * w' = 2 * b * v) (c0 : c ≠ 0) (k0 : k ≠ 0) (w0 : w ≠ 0) :
    (c * k * w) ^ 3 = 2 * b ^ 3 * c ^ 3 + 6 * b ^ 3 * c * d ^ 2 * v ^ 2 ∧ c * k * w' = 4 * b ^ 3 * c * d ^ 2 * v * ((c * k * w) ^ 2)⁻¹ := by
  constructor
  · linear_combination c ^ 3 * k ^ 3 * hw + c * (a + b * v ^ 2) * hk - 2 * b ^ 2 * c * h
  · field_simp
    linear_combination 3⁻¹ * k ^ 3 * c ^ 2 * hw' + 3⁻¹ * 2 * b * v * hk

/-- The principal cube root of a quadratic binomial that is off the cut. -/
theorem complex_cube_root_of_quadratic_binomial {a b v : ℂ} (hv : a + b * v ^ 2 ∈ Complex.slitPlane) :
    ((a + b * v ^ 2) ^ (3⁻¹ : ℂ)) ^ 3 = a + b * v ^ 2 ∧ (a + b * v ^ 2) ^ (3⁻¹ : ℂ) ≠ 0 ∧
      ∃ W', HasDerivAt (fun v => (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) W' v ∧ 3 * ((a + b * v ^ 2) ^ (3⁻¹ : ℂ)) ^ 2 * W' = 2 * b * v := by
  have hU : HasDerivAt (fun v : ℂ => a + b * v ^ 2) (b * (2 * v)) v := by simpa using (((hasDerivAt_id' v).fun_pow 2).const_mul b).const_add a
  obtain ⟨r3, r0, dr⟩ := complex_third_power_and_derivative hU hv
  dsimp only at r3 r0 dr
  refine ⟨r3, r0, _, dr, ?_⟩
  generalize (a + b * v ^ 2) ^ (3⁻¹ : ℂ) = r at *
  rw [← r3]
  field_simp

/-- **The antiderivative of `1/((c + d x) (a + b x²)^(1/3))`** for `b c² = 3 a d²`. -/
theorem hasDerivAt_complex_linear_cube_root {a b c d k s t : ℂ} (hs : s ^ 2 = 3) (h : b * c ^ 2 = 3 * a * d ^ 2) (hk : k ^ 3 * c ^ 2 = 6 * b ^ 2 * d ^ 2)
    (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (k0 : k ≠ 0) (hu : a + b * t ^ 2 ∈ Complex.slitPlane)
    (h1 : 1 + (s⁻¹ + 2 * b * (c + -1 * d * t) * (s * c * k * (a + b * t ^ 2) ^ (3⁻¹ : ℂ))⁻¹) ^ 2 ∈ Complex.slitPlane) (h2 : c + d * t ∈ Complex.slitPlane)
    (h3 : b * c + -1 * b * d * t + -1 * c * k * (a + b * t ^ 2) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -1 * s * b * d * ComplexFunctions.arctan (s⁻¹ + 2 * b * (c + -1 * d * v) * (s * c * k * (a + b * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹) * (c ^ 2 * k ^ 2)⁻¹ +
        -1 * 3 * b * d * Complex.log (c + d * v) * (2 * c ^ 2 * k ^ 2)⁻¹ +
        3 * b * d * Complex.log (b * c + -1 * b * d * v + -1 * c * k * (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) * (2 * c ^ 2 * k ^ 2)⁻¹)
      (((c + d * t) * (a + b * t ^ 2) ^ (3⁻¹ : ℂ))⁻¹) t := by
  obtain ⟨w3, w0, W', hW, e⟩ := complex_cube_root_of_quadratic_binomial hu
  obtain ⟨P3, dP⟩ := linear_cube_root_cubes h hk w3 e c0 k0 w0
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have D0 : s * c * k * (a + b * t ^ 2) ^ (3⁻¹ : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero s0 c0) k0) w0
  have dN : HasDerivAt (fun v : ℂ => 2 * b * (c + -1 * d * v)) (2 * b * (-1 * d)) t := by simpa using (((hasDerivAt_id' t).const_mul (-1 * d)).const_add c).const_mul (2 * b)
  have dL : HasDerivAt (fun v : ℂ => c + d * v) d t := by simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have dM : HasDerivAt (fun v : ℂ => b * c + -1 * b * d * v + -1 * c * k * (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) (-1 * b * d + -1 * c * k * W') t := by
    simpa using (((hasDerivAt_id' t).const_mul (-1 * b * d)).const_add (b * c)).fun_add (hW.const_mul (-1 * c * k))
  have d1 := ((Toolkit.ArctanDerivativeLaws.complex_away_from_log_cut HeadInterpretation.none).arctan _ h1).comp t ((dN.fun_mul ((hW.const_mul (s * c * k)).fun_inv D0)).const_add s⁻¹)
  have d2 := (Complex.hasDerivAt_log h2).comp t dL
  have d3 := (Complex.hasDerivAt_log h3).comp t dM
  refine ((((d1.const_mul (-1 * s * b * d)).mul_const _).add ((d2.const_mul (-1 * 3 * b * d)).mul_const _)).add ((d3.const_mul (3 * b * d)).mul_const _)).congr_deriv ?_
  have L0 := Complex.slitPlane_ne_zero h2
  have M0 := Complex.slitPlane_ne_zero h3
  have U0 := Complex.slitPlane_ne_zero h1
  clear d1 d2 d3 dN dL dM h1 h2 h3 hW hu e
  generalize (a + b * t ^ 2) ^ (3⁻¹ : ℂ) = w at *
  have hP : c * k * w ≠ 0 := mul_ne_zero (mul_ne_zero c0 k0) w0
  have hU : 1 + (s⁻¹ + 2 * b * (c + -1 * d * t) * (s * c * k * w)⁻¹) ^ 2 =
      4 * 3⁻¹ * (((b * (c - d * t)) ^ 2 + b * (c - d * t) * (c * k * w) + (c * k * w) ^ 2) * ((c * k * w) ^ 2)⁻¹) := by
    rw [show s⁻¹ + 2 * b * (c + -1 * d * t) * (s * c * k * w)⁻¹ = (1 + 2 * (b * (c - d * t)) * (c * k * w)⁻¹) * s⁻¹ by field_simp; ring, mul_pow, inv_pow, hs]
    generalize c * k * w = P at *
    field_simp
    ring
  have hV : 2 * b * (-1 * d) * (s * c * k * w)⁻¹ + 2 * b * (c + -1 * d * t) * (-(s * c * k * W') / (s * c * k * w) ^ 2) =
      -(2 * b * s⁻¹ * (d * (c * k * w) + (c - d * t) * (c * k * W')) * ((c * k * w) ^ 2)⁻¹) := by field_simp; ring
  have hM : -1 * b * d + -1 * c * k * W' = -(b * d + c * k * W') := by ring
  have hM' : b * c + -1 * b * d * t + -1 * c * k * w = b * c - b * d * t - c * k * w := by ring
  have hR : ((c + d * t) * w)⁻¹ = 6 * b ^ 2 * d ^ 2 * c * (c ^ 2 * k ^ 2 * (c + d * t) * (c * k * w))⁻¹ := by rw [← hk]; field_simp
  rw [hM'] at M0
  rw [hU] at U0
  rw [hU, hV, hM, hM', hR, dP]
  clear hU hV hM hM' hR dP w3 h hk D0 W'
  have Q0 := left_ne_zero_of_mul (right_ne_zero_of_mul U0)
  generalize c * k * w = P at *
  have F1 : (b * c - b * d * t - P) * ((b * (c - d * t)) ^ 2 + b * (c - d * t) * P + P ^ 2) = -(b ^ 3 * (c + d * t) ^ 3) := by linear_combination -P3
  have F2 : P ^ 3 + 4 * b ^ 2 * c * d * t * (b * (c - d * t)) = 2 * b ^ 3 * c * (c + d * t) ^ 2 := by linear_combination P3
  have F3 : 2 * b * c * (b * c - b * d * t - P) ^ 2 + P ^ 2 * (b * c - b * d * t - P) + b * (c + d * t) * (P ^ 2 + 4 * b ^ 2 * c * d * t) +
      4 * b * c * P * (b * c - b * d * t - P) = 0 := by linear_combination -P3
  have T : (4 * 3⁻¹ * (((b * (c - d * t)) ^ 2 + b * (c - d * t) * P + P ^ 2) * (P ^ 2)⁻¹))⁻¹ *
      -(2 * b * s⁻¹ * (d * P + (c - d * t) * (4 * b ^ 3 * c * d ^ 2 * t * (P ^ 2)⁻¹)) * (P ^ 2)⁻¹) =
      3 * b * c * d * s⁻¹ * (b * c - b * d * t - P) * (P ^ 2 * (c + d * t))⁻¹ := by
    have e : d * P + (c - d * t) * (4 * b ^ 3 * c * d ^ 2 * t * (P ^ 2)⁻¹) = d * (2 * b ^ 3 * c * (c + d * t) ^ 2) * (P ^ 2)⁻¹ := by
      rw [← F2]; field_simp
    have aux : ∀ M Q X : ℂ, M ≠ 0 → Q ≠ 0 → M * Q = -X → Q⁻¹ = -(M * X⁻¹) := fun M Q X hM hQ h => by
      rw [show X = -(M * Q) by linear_combination h]; field_simp
    rw [e, mul_inv, mul_inv _ (P ^ 2)⁻¹, inv_inv, aux _ _ _ M0 Q0 F1]
    field_simp
    ring
  rw [T]
  clear T F1 F2 U0 Q0 P3
  generalize b * c - b * d * t - P = M at *
  generalize c + d * t = L at *
  field_simp
  linear_combination -3 * F3

/-- The three listed expressions of the antiderivative vary. -/
theorem linear_cube_root_varies {a b c d k s t : ℂ} (hs : s ^ 2 = 3) (h : b * c ^ 2 = 3 * a * d ^ 2) (hk : k ^ 3 * c ^ 2 = 6 * b ^ 2 * d ^ 2)
    (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (k0 : k ≠ 0) (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + (s⁻¹ + 2 * b * (c + -1 * d * v) * (s * c * k * (a + b * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹) ^ 2) ∧
      HasNonzeroDerivativeNear t (fun v => c + d * v) ∧
      HasNonzeroDerivativeNear t (fun v => b * c + -1 * b * d * v + -1 * c * k * (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) := by
  have hid : HasNonzeroDerivativeNear t (fun v => v) := ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩
  have hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v : ℂ => v) v := .of_forall fun v => differentiableAt_id
  have P1 := hid.eventually_eval_ne_zero hd (.C (2 * b ^ 3 * c ^ 3) + .C (6 * b ^ 3 * c * d ^ 2) * .X ^ 2 + .C (8 * b ^ 3) * (.C c - .C d * .X) ^ 3) 0
    (by simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
        rw [show 2 * b ^ 3 * c ^ 3 + 6 * b ^ 3 * c * d ^ 2 * 0 ^ 2 + 8 * b ^ 3 * (c - d * 0) ^ 3 = 10 * (b * c) ^ 3 by ring]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (mul_ne_zero b0 c0)))
  have P2 := hid.eventually_eval_ne_zero hd ((.C (2 * b ^ 3 * c ^ 3) + .C (6 * b ^ 3 * c * d ^ 2) * .X ^ 2) ^ 2 + .C (64 * b ^ 6 * c ^ 3 * d ^ 3) * .X ^ 3) 0
    (by simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
        rw [show (2 * b ^ 3 * c ^ 3 + 6 * b ^ 3 * c * d ^ 2 * 0 ^ 2) ^ 2 + 64 * b ^ 6 * c ^ 3 * d ^ 3 * 0 ^ 3 = 4 * (b * c) ^ 6 by ring]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (mul_ne_zero b0 c0)))
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at P1 P2
  have P3 := eventually_ne_zero_linear c d0 t
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hn := nhdsWithin_le_nhds (s := {t}ᶜ) hu
  refine ⟨⟨deriv fun v => 1 + (s⁻¹ + 2 * b * (c + -1 * d * v) * (s * c * k * (a + b * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹) ^ 2, ?_⟩,
    ⟨fun _ => d, .of_forall fun v => ⟨by simpa using ((hasDerivAt_id' v).const_mul d).const_add c, d0⟩⟩,
    ⟨deriv fun v => b * c + -1 * b * d * v + -1 * c * k * (a + b * v ^ 2) ^ (3⁻¹ : ℂ), ?_⟩⟩
  · filter_upwards [hn, P1, P3] with v hv h1 L0
    obtain ⟨w3, w0, W', hW, e⟩ := complex_cube_root_of_quadratic_binomial hv
    obtain ⟨Q3, dP⟩ := linear_cube_root_cubes h hk w3 e c0 k0 w0
    have D0 : s * c * k * (a + b * v ^ 2) ^ (3⁻¹ : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero s0 c0) k0) w0
    have dN : HasDerivAt (fun v : ℂ => 2 * b * (c + -1 * d * v)) (2 * b * (-1 * d)) v := by simpa using (((hasDerivAt_id' v).const_mul (-1 * d)).const_add c).const_mul (2 * b)
    have dA := (((dN.fun_mul ((hW.const_mul (s * c * k)).fun_inv D0)).const_add s⁻¹).fun_pow 2).const_add 1
    refine ⟨dA.differentiableAt.hasDerivAt, ?_⟩
    rw [dA.deriv]
    clear dA dN hW e
    generalize (a + b * v ^ 2) ^ (3⁻¹ : ℂ) = w at *
    have hP : c * k * w ≠ 0 := mul_ne_zero (mul_ne_zero c0 k0) w0
    have hU : s⁻¹ + 2 * b * (c + -1 * d * v) * (s * c * k * w)⁻¹ = (c * k * w + 2 * b * (c - d * v)) * (s * (c * k * w))⁻¹ := by field_simp; ring
    have hV : 2 * b * (-1 * d) * (s * c * k * w)⁻¹ + 2 * b * (c + -1 * d * v) * (-(s * c * k * W') / (s * c * k * w) ^ 2) =
        -(2 * b * s⁻¹ * (d * (c * k * w) + (c - d * v) * (c * k * W')) * ((c * k * w) ^ 2)⁻¹) := by field_simp; ring
    rw [hU, hV, dP]
    generalize c * k * w = P at *
    have e : d * P + (c - d * v) * (4 * b ^ 3 * c * d ^ 2 * v * (P ^ 2)⁻¹) = d * (2 * b ^ 3 * c * (c + d * v) ^ 2) * (P ^ 2)⁻¹ := by
      field_simp; linear_combination Q3
    rw [e]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (fun h0 => h1 ?_) (inv_ne_zero (mul_ne_zero s0 hP))))) (neg_ne_zero.2
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) (inv_ne_zero s0)) (mul_ne_zero (mul_ne_zero d0 (mul_ne_zero (mul_ne_zero
        (mul_ne_zero two_ne_zero (pow_ne_zero 3 b0)) c0) (pow_ne_zero 2 L0))) (inv_ne_zero (pow_ne_zero 2 hP)))) (inv_ne_zero (pow_ne_zero 2 hP))))
    linear_combination -Q3 + (P ^ 2 - 2 * b * (c - d * v) * P + 4 * b ^ 2 * (c - d * v) ^ 2) * h0
  · filter_upwards [hn, P2] with v hv h1
    obtain ⟨w3, w0, W', hW, e⟩ := complex_cube_root_of_quadratic_binomial hv
    obtain ⟨Q3, dP⟩ := linear_cube_root_cubes h hk w3 e c0 k0 w0
    have dA : HasDerivAt (fun v : ℂ => b * c + -1 * b * d * v + -1 * c * k * (a + b * v ^ 2) ^ (3⁻¹ : ℂ)) (-1 * b * d + -1 * c * k * W') v := by
      simpa using (((hasDerivAt_id' v).const_mul (-1 * b * d)).const_add (b * c)).fun_add (hW.const_mul (-1 * c * k))
    refine ⟨dA.differentiableAt.hasDerivAt, ?_⟩
    rw [dA.deriv, show -1 * b * d + -1 * c * k * W' = -(b * d + c * k * W') by ring, dP]
    clear dA hW e dP
    generalize (a + b * v ^ 2) ^ (3⁻¹ : ℂ) = w at *
    have hP : c * k * w ≠ 0 := mul_ne_zero (mul_ne_zero c0 k0) w0
    generalize c * k * w = P at *
    refine neg_ne_zero.2 fun h0 => h1 ?_
    have h2 : P ^ 2 = -(4 * b ^ 2 * c * d * v) := by
      refine mul_left_cancel₀ (mul_ne_zero b0 d0) ?_
      field_simp at h0
      linear_combination h0
    rw [← Q3]
    linear_combination (P ^ 4 - 4 * b ^ 2 * c * d * v * P ^ 2 + 16 * b ^ 4 * c ^ 2 * d ^ 2 * v ^ 2) * h2

end OSR.Toolkit
