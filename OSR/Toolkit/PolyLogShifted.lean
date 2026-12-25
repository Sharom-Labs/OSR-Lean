module

public import OSR.Heads.RePolyLog
public import OSR.Toolkit.PolyLog
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PolyLogArctanh
import OSR.Toolkit.RePolyLogArctanh

@[expose] public section

/-! # Powers of `A` over `d + e x`, for `A' = b c/(1 - c² x²)`

With `u = 2 c (d + e x)/((c d + e) (1 + c x))`, `(A² ln (2/(1 + c x)) - A² ln u)' ` is reduced by polylogarithms of `1 - 2/(1 + c x)` and
`1 - u`. The statements cover `arctanh (c x)` and `arctanh (1/(c x))`, the logarithm and its real part, and the case `c d = e`, where
`u = 1`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {ln : 𝕜 → 𝕜} {S : 𝕜 → Prop} {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}
  {A v : 𝕜 → 𝕜} {b c d e q t : 𝕜}

omit [CharZero 𝕜] in
/-- A logarithm and the polylogarithms of orders 2, 3, and 4 that belong to it. -/
structure LogarithmAndPolyLogDerivativeLaws (ln : 𝕜 → 𝕜) (S : 𝕜 → Prop) (L : 𝕜 → 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  descent : ∀ {v : 𝕜 → 𝕜} {q t : 𝕜}, v t ∈ D → v t ≠ 0 → HasDerivAt v (v t * (-(2 * q))) t →
    HasDerivAt (fun x => L 2 (v x)) (2 * q * ln (1 - v t)) t ∧ HasDerivAt (fun x => L 3 (v x)) (-(2 * q * L 2 (v t))) t ∧
      HasDerivAt (fun x => L 4 (v x)) (-(2 * q * L 3 (v t))) t
  zero : L 2 0 = 0 ∧ L 3 0 = 0 ∧ L 4 0 = 0
  ln_one : ln 1 = 0
  ln_deriv : ∀ z, S z → z ≠ 0 ∧ HasDerivAt ln z⁻¹ z

omit [CharZero 𝕜] in
theorem PolyLogDerivativeLaws.logarithmAndPolyLogDerivativeLaws {I : FieldInterpretation 𝕜} (pl : PolyLogDerivativeLaws I L D) (h0 : (0 : 𝕜) ∈ D) (hln : ∀ z, S z → z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) :
    LogarithmAndPolyLogDerivativeLaws I.ln S L D :=
  ⟨fun hD h hv => pl.hasDerivAt_orders_two_three_four (l := fun x => I.ln (1 - _)) hD h hv rfl, ⟨pl.zero _, pl.zero _, pl.zero _⟩,
    by simpa [pl.zero] using (pl.one 0 h0).symm, hln⟩

theorem rePolyLogValue_zero (s : ℝ) : Heads.rePolyLogValue s 0 = 0 := by
  rw [Heads.rePolyLogValue, ite_eq_left one_pos, Heads.realPolyLog_zero_right]

/-- `ln|·|` and the real parts of the polylogarithms. -/
theorem logarithmAndPolyLogDerivativeLaws_real_parts : LogarithmAndPolyLogDerivativeLaws Real.log (fun z => z ≠ 0) Heads.rePolyLogValue {z | z ≠ 1} :=
  ⟨fun {v} _ _ hD h hv => hasDerivAt_rePolyLogValue_two_three_four (l := fun x => Real.log (1 - v x)) hD h hv rfl,
    ⟨rePolyLogValue_zero _, rePolyLogValue_zero _, rePolyLogValue_zero _⟩, Real.log_one, fun _ hz => ⟨hz, Real.hasDerivAt_log hz⟩⟩

/-- The argument `u`. -/
def linearRatio (c d e x : 𝕜) : 𝕜 := 2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹)

theorem linearRatio_one (hc : c ≠ 0) (x : 𝕜) : linearRatio c 1 0 x = 2 * (1 + c * x)⁻¹ := by
  simp only [linearRatio, mul_one, zero_mul, add_zero]
  linear_combination 2 * (1 + c * x)⁻¹ * mul_inv_cancel₀ hc

omit [CharZero 𝕜] in
theorem linearRatio_degenerate [CharZero 𝕜] (h3 : c * d + e ≠ 0) (h : c * d - e = 0) {x : 𝕜} (h1 : 1 + c * x ≠ 0) : linearRatio c d e x = 1 := by
  obtain rfl : e = c * d := by linear_combination -h
  have h4 : c * d ≠ 0 := fun h => h3 (by rw [h, add_zero])
  have c0 := left_ne_zero_of_mul h4
  have d0 := right_ne_zero_of_mul h4
  have h5 : c * d + c * d = 2 * (c * d) := by ring
  have h6 : d + c * d * x = d * (1 + c * x) := by ring
  rw [linearRatio, h5, h6]
  field_simp

/-- The part of the result with the argument `u`, for the square. -/
theorem LogarithmAndPolyLogDerivativeLaws.hasDerivAt_sq_mul_ln_linearRatio (I : FieldInterpretation 𝕜) (pl : LogarithmAndPolyLogDerivativeLaws ln S L D) (hA : HasDerivAt A (b * (c * (1 - (c * t) ^ 2)⁻¹)) t) (h1 : 1 + c * t ≠ 0)
    (h2 : 1 - c * t ≠ 0) (h3 : c * d + e ≠ 0) (hS : S (linearRatio c d e t)) (hD : 1 + -linearRatio c d e t ∈ D) :
    HasDerivAt (fun x => -(A x ^ 2 * ln (linearRatio c d e x)) + b * A x * L 2 (1 + -linearRatio c d e x) +
      b ^ 2 * 2⁻¹ * L 3 (1 + -linearRatio c d e x)) (-(A t ^ 2 * (e * (d + e * t)⁻¹ - c * (1 + c * t)⁻¹))) t := by
  by_cases h4 : c * d - e = 0
  · have k : ∀ᶠ x in 𝓝 t, linearRatio c d e x = 1 :=
      ((hasDerivAt_const_add_const_mul_id 1 c t).continuousAt.eventually_ne h1).mono fun x hx => linearRatio_degenerate h3 h4 hx
    refine ((hasDerivAt_const t (0 : 𝕜)).congr_deriv ?_).congr_of_eventuallyEq (k.mono fun x hx => ?_)
    · obtain rfl : e = c * d := by linear_combination -h4
      have h5 : c * d ≠ 0 := fun h => h3 (by rw [h, add_zero])
      have d0 := right_ne_zero_of_mul h5
      rw [show d + c * d * t = d * (1 + c * t) by ring]
      field_simp
      ring
    · simp only [hx, add_neg_cancel, pl.ln_one, pl.zero.1, pl.zero.2.1]
      ring
  · obtain ⟨k4, k5, k6⟩ := hasDerivAt_ln_linear_ratio_and_complement (I := { I with ln := ln, lnDefined := S }) pl.ln_deriv h1 h2 h3 h4 hS
    obtain ⟨g1, g2, -⟩ := pl.descent (v := fun x => 1 + -linearRatio c d e x) hD k4 k5
    have e2 : 1 - (1 + -linearRatio c d e t) = linearRatio c d e t := by ring
    rw [e2] at g1
    refine ((((hA.fun_pow 2).fun_mul k6).fun_neg.fun_add ((hA.const_mul b).fun_mul g1)).fun_add
      (g2.const_mul (b ^ 2 * 2⁻¹))).congr_deriv ?_
    simp only [linearRatio]
    push_cast
    ring

/-- The part of the result with the argument `u`, for the cube. -/
theorem LogarithmAndPolyLogDerivativeLaws.hasDerivAt_cube_mul_ln_linearRatio (I : FieldInterpretation 𝕜) (pl : LogarithmAndPolyLogDerivativeLaws ln S L D) (hA : HasDerivAt A (b * (c * (1 - (c * t) ^ 2)⁻¹)) t) (h1 : 1 + c * t ≠ 0)
    (h2 : 1 - c * t ≠ 0) (h3 : c * d + e ≠ 0) (hS : S (linearRatio c d e t)) (hD : 1 + -linearRatio c d e t ∈ D) :
    HasDerivAt (fun x => -(A x ^ 3 * ln (linearRatio c d e x)) + 3 * b * 2⁻¹ * A x ^ 2 * L 2 (1 + -linearRatio c d e x) +
      3 * b ^ 2 * 2⁻¹ * A x * L 3 (1 + -linearRatio c d e x) + 3 * b ^ 3 * 4⁻¹ * L 4 (1 + -linearRatio c d e x))
      (-(A t ^ 3 * (e * (d + e * t)⁻¹ - c * (1 + c * t)⁻¹))) t := by
  by_cases h4 : c * d - e = 0
  · have k : ∀ᶠ x in 𝓝 t, linearRatio c d e x = 1 :=
      ((hasDerivAt_const_add_const_mul_id 1 c t).continuousAt.eventually_ne h1).mono fun x hx => linearRatio_degenerate h3 h4 hx
    refine ((hasDerivAt_const t (0 : 𝕜)).congr_deriv ?_).congr_of_eventuallyEq (k.mono fun x hx => ?_)
    · obtain rfl : e = c * d := by linear_combination -h4
      have h5 : c * d ≠ 0 := fun h => h3 (by rw [h, add_zero])
      have d0 := right_ne_zero_of_mul h5
      rw [show d + c * d * t = d * (1 + c * t) by ring]
      field_simp
      ring
    · simp only [hx, add_neg_cancel, pl.ln_one, pl.zero.1, pl.zero.2.1, pl.zero.2.2]
      ring
  · obtain ⟨k4, k5, k6⟩ := hasDerivAt_ln_linear_ratio_and_complement (I := { I with ln := ln, lnDefined := S }) pl.ln_deriv h1 h2 h3 h4 hS
    obtain ⟨g1, g2, g3⟩ := pl.descent (v := fun x => 1 + -linearRatio c d e x) hD k4 k5
    have e2 : 1 - (1 + -linearRatio c d e t) = linearRatio c d e t := by ring
    rw [e2] at g1
    refine (((((hA.fun_pow 3).fun_mul k6).fun_neg.fun_add (((hA.fun_pow 2).const_mul (3 * b * 2⁻¹)).fun_mul g1)).fun_add
      ((hA.const_mul (3 * b ^ 2 * 2⁻¹)).fun_mul g2)).fun_add (g3.const_mul (3 * b ^ 3 * 4⁻¹))).congr_deriv ?_
    simp only [linearRatio]
    push_cast
    ring

/-- `A²/(d + e x)`. -/
theorem LogarithmAndPolyLogDerivativeLaws.hasDerivAt_sq_over_linear (I : FieldInterpretation 𝕜) (pl : LogarithmAndPolyLogDerivativeLaws ln S L D) (hA : HasDerivAt A (b * (c * (1 - (c * t) ^ 2)⁻¹)) t) (hc : c ≠ 0)
    (he : e ≠ 0) (h1 : 1 + c * t ≠ 0) (h2 : 1 - c * t ≠ 0) (h3 : c * d + e ≠ 0) (hS1 : S (2 * (1 + c * t)⁻¹))
    (hD1 : 1 + -(2 * (1 + c * t)⁻¹) ∈ D) (hS : S (linearRatio c d e t)) (hD : 1 + -linearRatio c d e t ∈ D) :
    HasDerivAt (fun x => (-(A x ^ 2 * ln (2 * (1 + c * x)⁻¹)) + b * A x * L 2 (1 + -(2 * (1 + c * x)⁻¹)) +
        b ^ 2 * 2⁻¹ * L 3 (1 + -(2 * (1 + c * x)⁻¹)) - (-(A x ^ 2 * ln (linearRatio c d e x)) + b * A x * L 2 (1 + -linearRatio c d e x) +
        b ^ 2 * 2⁻¹ * L 3 (1 + -linearRatio c d e x))) * e⁻¹) (A t ^ 2 * (d + e * t)⁻¹) t := by
  simp only [← linearRatio_one hc] at hS1 hD1 ⊢
  refine (((pl.hasDerivAt_sq_mul_ln_linearRatio (I := I) hA h1 h2 (by simpa using hc) hS1 hD1).fun_sub (pl.hasDerivAt_sq_mul_ln_linearRatio (I := I) hA h1 h2 h3 hS hD)).mul_const e⁻¹).congr_deriv ?_
  linear_combination A t ^ 2 * (d + e * t)⁻¹ * mul_inv_cancel₀ he

/-- `A³/(d + e x)`. -/
theorem LogarithmAndPolyLogDerivativeLaws.hasDerivAt_cube_over_linear (I : FieldInterpretation 𝕜) (pl : LogarithmAndPolyLogDerivativeLaws ln S L D) (hA : HasDerivAt A (b * (c * (1 - (c * t) ^ 2)⁻¹)) t) (hc : c ≠ 0)
    (he : e ≠ 0) (h1 : 1 + c * t ≠ 0) (h2 : 1 - c * t ≠ 0) (h3 : c * d + e ≠ 0) (hS1 : S (2 * (1 + c * t)⁻¹))
    (hD1 : 1 + -(2 * (1 + c * t)⁻¹) ∈ D) (hS : S (linearRatio c d e t)) (hD : 1 + -linearRatio c d e t ∈ D) :
    HasDerivAt (fun x => (-(A x ^ 3 * ln (2 * (1 + c * x)⁻¹)) + 3 * b * 2⁻¹ * A x ^ 2 * L 2 (1 + -(2 * (1 + c * x)⁻¹)) +
        3 * b ^ 2 * 2⁻¹ * A x * L 3 (1 + -(2 * (1 + c * x)⁻¹)) + 3 * b ^ 3 * 4⁻¹ * L 4 (1 + -(2 * (1 + c * x)⁻¹)) -
        (-(A x ^ 3 * ln (linearRatio c d e x)) + 3 * b * 2⁻¹ * A x ^ 2 * L 2 (1 + -linearRatio c d e x) +
        3 * b ^ 2 * 2⁻¹ * A x * L 3 (1 + -linearRatio c d e x) + 3 * b ^ 3 * 4⁻¹ * L 4 (1 + -linearRatio c d e x))) * e⁻¹)
      (A t ^ 3 * (d + e * t)⁻¹) t := by
  simp only [← linearRatio_one hc] at hS1 hD1 ⊢
  refine (((pl.hasDerivAt_cube_mul_ln_linearRatio (I := I) hA h1 h2 (by simpa using hc) hS1 hD1).fun_sub (pl.hasDerivAt_cube_mul_ln_linearRatio (I := I) hA h1 h2 h3 hS hD)).mul_const e⁻¹).congr_deriv ?_
  linear_combination A t ^ 3 * (d + e * t)⁻¹ * mul_inv_cancel₀ he

end OSR.Toolkit
