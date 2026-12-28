module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.ComplexCubeRootQuotient
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LogarithmCutValues

/-!
# The antiderivative of `1/((d + e x) (a + b x + c x²)^(1/3))` over ℂ

For `c² d² - b c d e + b² e² - 3 a c e² = 0`, off the cuts of the two logarithms and of the inverse tangent. With `P = k (a + b x + c x²)^(1/3)` for
`k³ = 3 c e² (2 c d - b e)`, `N = c d - b e - c e x` and `L = d + e x`, the sum of cubes `P³ = N³ + c³ L³` makes it elementary.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The principal cube root of a quadratic trinomial that is off the cut. -/
theorem complex_cube_root_of_quadratic_trinomial {a b c v : ℂ} (hv : a + b * v + c * v ^ 2 ∈ Complex.slitPlane) :
    ((a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ)) ^ 3 = a + b * v + c * v ^ 2 ∧ (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ) ≠ 0 ∧
      ∃ W', HasDerivAt (fun v => (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ)) W' v ∧ 3 * ((a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ)) ^ 2 * W' = b + 2 * c * v := by
  have hU : HasDerivAt (fun v : ℂ => a + b * v + c * v ^ 2) (b * 1 + c * (2 * v)) v := by
    simpa using (((hasDerivAt_id' v).const_mul b).const_add a).fun_add (((hasDerivAt_id' v).fun_pow 2).const_mul c)
  obtain ⟨r3, r0, dr⟩ := complex_third_power_and_derivative hU hv
  dsimp only at r3 r0 dr
  refine ⟨r3, r0, _, dr, ?_⟩
  generalize (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ) = r at *
  rw [← r3]
  field_simp

/-- The cube of the scaled cube root is a sum of two cubes, and its derivative. -/
theorem linear_cube_root_trinomial_cubes {K : Type} [Field K] [CharZero K] {a b c d e k w w' v : K}
    (h : c ^ 2 * d ^ 2 - b * c * d * e + b ^ 2 * e ^ 2 = 3 * a * c * e ^ 2) (hk : k ^ 3 = 3 * c * e ^ 2 * (2 * c * d - b * e))
    (hw : w ^ 3 = a + b * v + c * v ^ 2) (hw' : 3 * w ^ 2 * w' = b + 2 * c * v) (k0 : k ≠ 0) (w0 : w ≠ 0) :
    (k * w) ^ 3 = (c * d - b * e - c * e * v) ^ 3 + c ^ 3 * (d + e * v) ^ 3 ∧
      k * w' = c * e * (c ^ 2 * (d + e * v) ^ 2 - (c * d - b * e - c * e * v) ^ 2) * ((k * w) ^ 2)⁻¹ := by
  constructor
  · linear_combination k ^ 3 * hw + (a + b * v + c * v ^ 2) * hk - (2 * c * d - b * e) * h
  · field_simp
    linear_combination 3⁻¹ * k ^ 3 * hw' + 3⁻¹ * (b + 2 * c * v) * hk

/-- The slopes of the inverse tangent and the two logarithms add up, for `P³ = N³ + c³ L³`. -/
theorem linear_cube_root_slopes {K : Type} [Field K] [CharZero K] {c e k s ε N L P : K} (hε : ε ^ 2 = 1) (hs : s ^ 2 = 3) (P3 : P ^ 3 = N ^ 3 + c ^ 3 * L ^ 3)
    (c0 : c ≠ 0) (k0 : k ≠ 0) (L0 : L ≠ 0) (P0 : P ≠ 0) (M0 : N - P ≠ 0) (U0 : 1 + (s⁻¹ + ε * 2 * N * (s * ε * P)⁻¹) ^ 2 ≠ 0) :
    -1 * s * c * e * ((1 + (s⁻¹ + ε * 2 * N * (s * ε * P)⁻¹) ^ 2)⁻¹ * (ε * 2 * (-1 * c * e) * (s * ε * P)⁻¹ +
        ε * 2 * N * (-(s * ε * (c * e * (c ^ 2 * L ^ 2 - N ^ 2) * (P ^ 2)⁻¹)) / (s * ε * P) ^ 2))) * (k ^ 2)⁻¹ +
      -1 * 3 * c * e * (L⁻¹ * e) * (2 * k ^ 2)⁻¹ +
      3 * c * e * ((N - P)⁻¹ * -(c * e + c * e * (c ^ 2 * L ^ 2 - N ^ 2) * (P ^ 2)⁻¹)) * (2 * k ^ 2)⁻¹ =
    3 * c * e ^ 2 * (N + c * L) * (k ^ 2 * (L * P))⁻¹ := by
  have ε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hU : 1 + (s⁻¹ + ε * 2 * N * (s * ε * P)⁻¹) ^ 2 = 4 * 3⁻¹ * ((N ^ 2 + N * P + P ^ 2) * (P ^ 2)⁻¹) := by
    rw [show s⁻¹ + ε * 2 * N * (s * ε * P)⁻¹ = (1 + 2 * N * P⁻¹) * s⁻¹ by field_simp, mul_pow, inv_pow, hs]
    field_simp
    ring
  have hV : ε * 2 * (-1 * c * e) * (s * ε * P)⁻¹ + ε * 2 * N * (-(s * ε * (c * e * (c ^ 2 * L ^ 2 - N ^ 2) * (P ^ 2)⁻¹)) / (s * ε * P) ^ 2) =
      -(2 * c * e * s⁻¹ * (P ^ 3 + N * (c ^ 2 * L ^ 2 - N ^ 2)) * (P ^ 4)⁻¹) := by field_simp; ring
  rw [hU] at U0
  have Q0 := left_ne_zero_of_mul (right_ne_zero_of_mul U0)
  have F1 : (N - P) * (N ^ 2 + N * P + P ^ 2) = -(c ^ 3 * L ^ 3) := by linear_combination -P3
  have F2 : P ^ 3 + N * (c ^ 2 * L ^ 2 - N ^ 2) = c ^ 2 * L ^ 2 * (N + c * L) := by linear_combination P3
  have aux : ∀ M Q X : K, M ≠ 0 → Q ≠ 0 → M * Q = -X → Q⁻¹ = -(M * X⁻¹) := fun M Q X hM hQ h => by
    rw [show X = -(M * Q) by linear_combination h]; field_simp
  rw [hU, hV, F2, mul_inv, mul_inv _ (P ^ 2)⁻¹, inv_inv, aux _ _ _ M0 Q0 F1]
  clear hU hV F1 F2 U0 Q0 aux
  generalize hM : N - P = M at *
  field_simp
  subst hM
  linear_combination 4 * e ^ 2 * P3

/-- **The antiderivative of `1/((d + e x) (a + b x + c x²)^(1/3))`**. The two rules take `ε = 1` and `ε = -1`. -/
theorem hasDerivAt_complex_linear_cube_root_trinomial {a b c d e k s t ε : ℂ} (hε : ε ^ 2 = 1) (hs : s ^ 2 = 3)
    (h : c ^ 2 * d ^ 2 - b * c * d * e + b ^ 2 * e ^ 2 = 3 * a * c * e ^ 2) (hk : k ^ 3 = ε * (3 * c * e ^ 2 * (2 * c * d - b * e)))
    (c0 : c ≠ 0) (k0 : k ≠ 0) (hu : a + b * t + c * t ^ 2 ∈ Complex.slitPlane)
    (h1 : 1 + (s⁻¹ + ε * 2 * (c * d + -1 * b * e + -1 * c * e * t) * (s * k * (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ))⁻¹) ^ 2 ∈ Complex.slitPlane)
    (h2 : d + e * t ∈ Complex.slitPlane)
    (h3 : c * d + -1 * b * e + -1 * c * e * t + -ε * k * (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => -1 * s * c * e * ComplexFunctions.arctan (s⁻¹ + ε * 2 * (c * d + -1 * b * e + -1 * c * e * v) * (s * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹) * (k ^ 2)⁻¹ +
        -1 * 3 * c * e * Complex.log (d + e * v) * (2 * k ^ 2)⁻¹ +
        3 * c * e * Complex.log (c * d + -1 * b * e + -1 * c * e * v + -ε * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ)) * (2 * k ^ 2)⁻¹)
      (((d + e * t) * (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ))⁻¹) t := by
  have ε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
  obtain ⟨w3, w0, W', hW, e'⟩ := complex_cube_root_of_quadratic_trinomial hu
  have hk' : (ε * k) ^ 3 = 3 * c * e ^ 2 * (2 * c * d - b * e) := by linear_combination ε ^ 3 * hk + (ε ^ 2 + 1) * (3 * c * e ^ 2 * (2 * c * d - b * e)) * hε
  obtain ⟨P3, dP⟩ := linear_cube_root_trinomial_cubes h hk' w3 e' (mul_ne_zero ε0 k0) w0
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have D0 : s * k * (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero s0 k0) w0
  have dN0 : HasDerivAt (fun v : ℂ => c * d + -1 * b * e + -1 * c * e * v) (-1 * c * e) t := by simpa using ((hasDerivAt_id' t).const_mul (-1 * c * e)).const_add (c * d + -1 * b * e)
  have dL : HasDerivAt (fun v : ℂ => d + e * v) e t := by simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have d1 := ((Toolkit.ArctanDerivativeLaws.complex_away_from_log_cut HeadInterpretation.none).arctan _ h1).comp t
    (((dN0.const_mul (ε * 2)).fun_mul ((hW.const_mul (s * k)).fun_inv D0)).const_add s⁻¹)
  have d2 := (Complex.hasDerivAt_log h2).comp t dL
  have d3 := (Complex.hasDerivAt_log h3).comp t (dN0.fun_add (hW.const_mul (-ε * k)))
  refine ((((d1.const_mul (-1 * s * c * e)).mul_const _).add ((d2.const_mul (-1 * 3 * c * e)).mul_const _)).add ((d3.const_mul (3 * c * e)).mul_const _)).congr_deriv ?_
  have L0 := Complex.slitPlane_ne_zero h2
  have M0 := Complex.slitPlane_ne_zero h3
  have U0 := Complex.slitPlane_ne_zero h1
  clear d1 d2 d3 dN0 dL h1 h2 h3 hW hu e'
  generalize (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ) = w at *
  have hP : ε * k * w ≠ 0 := mul_ne_zero (mul_ne_zero ε0 k0) w0
  have e1 : s * k * w = s * ε * (ε * k * w) := by linear_combination -s * k * w * hε
  have e2 : s * k * W' = s * ε * (ε * k * W') := by linear_combination -s * k * W' * hε
  have hR : ((d + e * t) * w)⁻¹ = 3 * c * e ^ 2 * (2 * c * d - b * e) * (k ^ 2 * ((d + e * t) * (ε * k * w)))⁻¹ := by
    rw [← hk', mul_pow, show ε ^ 3 = ε by linear_combination ε * hε]; field_simp
  have hM : c * d + -1 * b * e + -1 * c * e * t + -ε * k * w = c * d + -1 * b * e + -1 * c * e * t - ε * k * w := by ring
  have hM' : -1 * c * e + -ε * k * W' = -(c * e + ε * k * W') := by ring
  rw [hM] at M0
  rw [e1] at U0
  rw [hR, hM, hM', e1, e2, dP]
  clear e1 e2 hR hM hM' dP w3 hk hk' h D0 W'
  generalize ε * k * w = P at *
  have hN : 2 * c * d - b * e = c * d + -1 * b * e + -1 * c * e * t + c * (d + e * t) := by ring
  rw [hN]
  have hN' : c * d - b * e - c * e * t = c * d + -1 * b * e + -1 * c * e * t := by ring
  rw [hN'] at P3 ⊢
  generalize c * d + -1 * b * e + -1 * c * e * t = N at *
  generalize d + e * t = L at *
  exact linear_cube_root_slopes hε hs P3 c0 k0 L0 hP M0 U0

/-- The three listed expressions of the antiderivative vary. -/
theorem linear_cube_root_trinomial_varies {a b c d e k s t ε : ℂ} (hε : ε ^ 2 = 1) (hs : s ^ 2 = 3)
    (h : c ^ 2 * d ^ 2 - b * c * d * e + b ^ 2 * e ^ 2 = 3 * a * c * e ^ 2) (hk : k ^ 3 = ε * (3 * c * e ^ 2 * (2 * c * d - b * e)))
    (c0 : c ≠ 0) (e0 : e ≠ 0) (k0 : k ≠ 0) (hu : ∀ᶠ v in 𝓝 t, a + b * v + c * v ^ 2 ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t (fun v => 1 + (s⁻¹ + ε * 2 * (c * d + -1 * b * e + -1 * c * e * v) * (s * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹) ^ 2) ∧
      HasNonzeroDerivativeNear t (fun v => d + e * v) ∧
      HasNonzeroDerivativeNear t (fun v => c * d + -1 * b * e + -1 * c * e * v + -ε * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ)) := by
  have ε0 : ε ≠ 0 := by rintro rfl; norm_num at hε
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have g0 : 2 * c * d - b * e ≠ 0 := fun h0 => pow_ne_zero 3 k0 (by rw [hk, h0]; ring)
  have hk' : (ε * k) ^ 3 = 3 * c * e ^ 2 * (2 * c * d - b * e) := by linear_combination ε ^ 3 * hk + (ε ^ 2 + 1) * (3 * c * e ^ 2 * (2 * c * d - b * e)) * hε
  have hid : HasNonzeroDerivativeNear t (fun v => v) := .var t
  have hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v : ℂ => v) v := .of_forall fun v => differentiableAt_id
  have P1 := hid.eventually_eval_ne_zero hd ((.C c * (.C d + .C e * .X)) ^ 3 + .C 9 * (.C (c * d - b * e) - .C (c * e) * .X) ^ 3) (-d * e⁻¹)
    (by simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
        rw [show (c * (d + e * (-d * e⁻¹))) ^ 3 + 9 * (c * d - b * e - c * e * (-d * e⁻¹)) ^ 3 = 9 * (2 * c * d - b * e) ^ 3 by field_simp; ring]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 3 g0))
  have P2 := hid.eventually_eval_ne_zero hd (((.C (c * d - b * e) - .C (c * e) * .X) ^ 3 + (.C c * (.C d + .C e * .X)) ^ 3) ^ 2 -
      ((.C (c * d - b * e) - .C (c * e) * .X) ^ 2 - (.C c * (.C d + .C e * .X)) ^ 2) ^ 3) ((c * d - b * e) * (c * e)⁻¹)
    (by simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
        rw [show c * d - b * e - c * e * ((c * d - b * e) * (c * e)⁻¹) = 0 by field_simp; ring,
          show c * (d + e * ((c * d - b * e) * (c * e)⁻¹)) = 2 * c * d - b * e by field_simp; ring,
          show ((0 : ℂ) ^ 3 + (2 * c * d - b * e) ^ 3) ^ 2 - (0 ^ 2 - (2 * c * d - b * e) ^ 2) ^ 3 = 2 * (2 * c * d - b * e) ^ 6 by ring]
        exact mul_ne_zero two_ne_zero (pow_ne_zero 6 g0))
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at P1 P2
  have PL := eventually_ne_zero_linear d e0 t
  have hn := nhdsWithin_le_nhds (s := {t}ᶜ) hu
  have dN (v : ℂ) : HasDerivAt (fun v : ℂ => c * d + -1 * b * e + -1 * c * e * v) (-1 * c * e) v := by
    simpa using ((hasDerivAt_id' v).const_mul (-1 * c * e)).const_add (c * d + -1 * b * e)
  refine ⟨⟨deriv fun v => 1 + (s⁻¹ + ε * 2 * (c * d + -1 * b * e + -1 * c * e * v) * (s * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹) ^ 2, ?_⟩,
    ⟨fun _ => e, .of_forall fun v => ⟨by simpa using ((hasDerivAt_id' v).const_mul e).const_add d, e0⟩⟩,
    ⟨deriv fun v => c * d + -1 * b * e + -1 * c * e * v + -ε * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ), ?_⟩⟩
  · filter_upwards [hn, P1, PL] with v hv h1 L0
    obtain ⟨w3, w0, W', hW, e'⟩ := complex_cube_root_of_quadratic_trinomial hv
    obtain ⟨Q3, dP⟩ := linear_cube_root_trinomial_cubes h hk' w3 e' (mul_ne_zero ε0 k0) w0
    have D0 : s * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero s0 k0) w0
    have dA := (((((dN v).const_mul (ε * 2)).fun_mul ((hW.const_mul (s * k)).fun_inv D0)).const_add s⁻¹).fun_pow 2).const_add 1
    refine ⟨dA.differentiableAt.hasDerivAt, ?_⟩
    rw [dA.deriv]
    clear dA hW e'
    generalize (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ) = w at *
    have hP : ε * k * w ≠ 0 := mul_ne_zero (mul_ne_zero ε0 k0) w0
    rw [show s * k * w = s * ε * (ε * k * w) by linear_combination -s * k * w * hε, show s * k * W' = s * ε * (ε * k * W') by linear_combination -s * k * W' * hε, dP]
    generalize ε * k * w = P at *
    have hN : c * d + -1 * b * e + -1 * c * e * v = c * d - b * e - c * e * v := by ring
    rw [hN]
    have hG : c * d - b * e - c * e * v + c * (d + e * v) = 2 * c * d - b * e := by ring
    generalize c * d - b * e - c * e * v = N at *
    generalize d + e * v = L at *
    have hV : ε * 2 * (-1 * c * e) * (s * ε * P)⁻¹ + ε * 2 * N * (-(s * ε * (c * e * (c ^ 2 * L ^ 2 - N ^ 2) * (P ^ 2)⁻¹)) / (s * ε * P) ^ 2) =
        -(2 * c * e * s⁻¹ * (c ^ 2 * L ^ 2 * (N + c * L)) * (P ^ 4)⁻¹) := by
      rw [show c ^ 2 * L ^ 2 * (N + c * L) = P ^ 3 + N * (c ^ 2 * L ^ 2 - N ^ 2) by linear_combination -Q3]; field_simp; ring
    rw [hV, hG, show s⁻¹ + ε * 2 * N * (s * ε * P)⁻¹ = (P + 2 * N) * (s * P)⁻¹ by field_simp]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (fun h0 => h1 ?_) (inv_ne_zero (mul_ne_zero s0 hP))))) (neg_ne_zero.2
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c0) e0) (inv_ne_zero s0)) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 L0)) g0))
        (inv_ne_zero (pow_ne_zero 4 hP))))
    linear_combination -Q3 + (P ^ 2 - 2 * N * P + 4 * N ^ 2) * h0
  · filter_upwards [hn, P2] with v hv h1
    obtain ⟨w3, w0, W', hW, e'⟩ := complex_cube_root_of_quadratic_trinomial hv
    obtain ⟨Q3, dP⟩ := linear_cube_root_trinomial_cubes h hk' w3 e' (mul_ne_zero ε0 k0) w0
    have dA := (dN v).fun_add (hW.const_mul (-ε * k))
    refine ⟨dA.differentiableAt.hasDerivAt, ?_⟩
    rw [dA.deriv, show -1 * c * e + -ε * k * W' = -(c * e + ε * k * W') by ring, dP]
    clear dA hW e' dP
    generalize (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ) = w at *
    have hP : ε * k * w ≠ 0 := mul_ne_zero (mul_ne_zero ε0 k0) w0
    generalize ε * k * w = P at *
    generalize c * d - b * e - c * e * v = N at *
    generalize d + e * v = L at *
    refine neg_ne_zero.2 fun h0 => h1 ?_
    have h2 : P ^ 2 = N ^ 2 - (c * L) ^ 2 := by
      refine mul_left_cancel₀ (mul_ne_zero c0 e0) ?_
      field_simp at h0
      linear_combination h0
    rw [mul_pow c L 3, ← Q3, ← h2]
    ring

/-- A sum with a logarithm of a linear function that is negative at a point has no derivative there, if the other terms are continuous. -/
theorem not_hasDerivAt_add_log_of_neg_real {A B : ℂ → ℂ} {p q d e t D : ℂ} (hA : ContinuousAt A t) (hB : ContinuousAt B t) (p0 : p ≠ 0) (q0 : q ≠ 0) (e0 : e ≠ 0)
    (hre : (d + e * t).re < 0) (him : (d + e * t).im = 0) : ¬HasDerivAt (fun v => A v + p * Complex.log (d + e * v) * q + B v) D t := fun h => by
  have h1 : ContinuousAt (fun v => ((A v + p * Complex.log (d + e * v) * q + B v) - A v - B v) * (p⁻¹ * q⁻¹)) t := ((h.continuousAt.sub hA).sub hB).mul_const _
  have h2 : ContinuousAt (fun v => Complex.log (d + e * v)) t := h1.congr (.of_forall fun v => by field_simp; ring)
  have h3 : ContinuousAt (fun z : ℂ => Complex.log (d + e * ((z - d) * e⁻¹))) (d + e * t) := by
    refine ContinuousAt.comp (f := fun z : ℂ => (z - d) * e⁻¹) (g := fun v => Complex.log (d + e * v)) ?_ (by fun_prop)
    change ContinuousAt (fun v => Complex.log (d + e * v)) ((d + e * t - d) * e⁻¹)
    rwa [show (d + e * t - d) * e⁻¹ = t by field_simp; ring]
  refine CalculusAudit.not_continuousAt_log_of_neg_real hre him (h3.congr (.of_forall fun z => ?_))
  change Complex.log (d + e * ((z - d) * e⁻¹)) = Complex.log z
  congr 1
  field_simp
  ring

/-- For real values of the listed expressions, the antiderivative jumps where `d + e x` is negative. -/
theorem not_hasDerivAt_complex_linear_cube_root_trinomial {a b c d e k s t ε D : ℂ} (u m : ℝ) (s0 : s ≠ 0) (c0 : c ≠ 0) (e0 : e ≠ 0) (k0 : k ≠ 0)
    (hu : a + b * t + c * t ^ 2 ∈ Complex.slitPlane)
    (h1 : s⁻¹ + ε * 2 * (c * d + -1 * b * e + -1 * c * e * t) * (s * k * (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ))⁻¹ = u)
    (h3 : c * d + -1 * b * e + -1 * c * e * t + -ε * k * (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ) = m) (m0 : 0 < m)
    (hre : (d + e * t).re < 0) (him : (d + e * t).im = 0) :
    ¬HasDerivAt (fun v => -1 * s * c * e * ComplexFunctions.arctan (s⁻¹ + ε * 2 * (c * d + -1 * b * e + -1 * c * e * v) * (s * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹) * (k ^ 2)⁻¹ +
        -1 * 3 * c * e * Complex.log (d + e * v) * (2 * k ^ 2)⁻¹ +
        3 * c * e * Complex.log (c * d + -1 * b * e + -1 * c * e * v + -ε * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ)) * (2 * k ^ 2)⁻¹) D t := by
  obtain ⟨-, w0, W', hW, -⟩ := complex_cube_root_of_quadratic_trinomial hu
  have D0 : s * k * (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero s0 k0) w0
  have cN : ContinuousAt (fun v : ℂ => c * d + -1 * b * e + -1 * c * e * v) t := by fun_prop
  have h1' : 1 + (s⁻¹ + ε * 2 * (c * d + -1 * b * e + -1 * c * e * t) * (s * k * (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ))⁻¹) ^ 2 ∈ Complex.slitPlane := by
    rw [h1, show (1 + (u : ℂ) ^ 2) = ((1 + u ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_mem_slitPlane]
    positivity
  have cA := ((Toolkit.ArctanDerivativeLaws.complex_away_from_log_cut HeadInterpretation.none).arctan _ h1').continuousAt.comp
    (f := fun v => s⁻¹ + ε * 2 * (c * d + -1 * b * e + -1 * c * e * v) * (s * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ))⁻¹)
    (((cN.const_mul (ε * 2)).mul ((hW.continuousAt.const_mul (s * k)).inv₀ D0)).const_add s⁻¹)
  have cB := (Complex.hasDerivAt_log (show c * d + -1 * b * e + -1 * c * e * t + -ε * k * (a + b * t + c * t ^ 2) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane by
    rw [h3, Complex.ofReal_mem_slitPlane]; exact m0)).continuousAt.comp
    (f := fun v => c * d + -1 * b * e + -1 * c * e * v + -ε * k * (a + b * v + c * v ^ 2) ^ (3⁻¹ : ℂ)) (cN.add (hW.continuousAt.const_mul (-ε * k)))
  exact not_hasDerivAt_add_log_of_neg_real ((cA.const_mul (-1 * s * c * e)).mul_const (k ^ 2)⁻¹) ((cB.const_mul (3 * c * e)).mul_const (2 * k ^ 2)⁻¹)
    (mul_ne_zero (mul_ne_zero (by norm_num) c0) e0) (inv_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 k0))) e0 hre him

end OSR.Toolkit
