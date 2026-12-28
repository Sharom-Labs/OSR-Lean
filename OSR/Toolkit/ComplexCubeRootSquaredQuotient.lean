module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ComplexCubeRootQuotient
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SquareRootRatio

@[expose] public section

/-!
# The square of a cube root over a cube root, over ℂ

The antiderivative of `1/((a + b x) (c + d x)^(1/3) (e + f x)^(1/3))` for `2 b d e = b c f + a d f`, off the cuts of its two
logarithms and its arctangent, and the proof that the arguments of the second logarithm and of the arctangent are
not constant near any point.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The derivative of the result of 1.1.1.3 #55, with `u = a + b x`, `z = (c + d x)^(1/3)`, `r = (e + f x)^(1/3)` and
`k = b c - a d`. -/
theorem cube_root_squared_linear_quotient_value {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {p b d f k u r z : 𝕜}
    (h1 : b * z ^ 3 - d * u = k) (h2 : b ^ 2 * r ^ 3 = k * p ^ 3 * (2 * b * z ^ 3 - k)) (hf : f * b = 2 * d * k * p ^ 3)
    (p0 : p ≠ 0) (b0 : b ≠ 0) (d0 : d ≠ 0) (k0 : k ≠ 0) (u0 : u ≠ 0) (r0 : r ≠ 0) (z0 : z ≠ 0) :
    (2 * p * k)⁻¹ * -(b * u⁻¹) + (2 * p * k)⁻¹ * (-(3 * 2⁻¹) * (r ^ 2 * (p ^ 2 * z ^ 4 + p * z ^ 2 * r + r ^ 2)⁻¹) *
        (p * z ^ 2 * r⁻¹ * (3⁻¹ * (2 * d * r ^ 3 - f * z ^ 3) * (z ^ 3 * r ^ 3)⁻¹))) +
      3 * (4 * p * k)⁻¹ * ((p * z ^ 2 - r)⁻¹ * (p * (2 * z * (3⁻¹ * z * (z ^ 3)⁻¹ * d)) - 3⁻¹ * r * (r ^ 3)⁻¹ * f)) =
      (u * z * r)⁻¹ := by
  obtain ⟨N, hN⟩ : ∃ N, N = p ^ 2 * z ^ 4 + p * z ^ 2 * r + r ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = p * z ^ 2 - r := ⟨_, rfl⟩
  have hNM : N * M * b ^ 2 = p ^ 3 * d ^ 2 * u ^ 2 := by
    rw [hN, hM]; linear_combination -h2 + p ^ 3 * (b * z ^ 3 - k + d * u) * h1
  have hNM0 : N * M * b ^ 2 ≠ 0 := hNM ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero 3 p0) (pow_ne_zero 2 d0)) (pow_ne_zero 2 u0)
  have N0 : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hNM0)
  have M0 : M ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hNM0)
  have ef : f = 2 * d * k * p ^ 3 * b⁻¹ := by rw [← hf, mul_inv_cancel_right₀ b0]
  have e1 : 2 * d * r ^ 3 - f * z ^ 3 = 2 * d ^ 2 * k * p ^ 3 * u * (b ^ 2)⁻¹ := by
    rw [ef]; field_simp; linear_combination h2 + k * p ^ 3 * h1
  have eN : N⁻¹ = M * b ^ 2 * (p ^ 3 * d ^ 2 * u ^ 2)⁻¹ := by rw [← hNM]; field_simp
  have eM : M⁻¹ = N * b ^ 2 * (p ^ 3 * d ^ 2 * u ^ 2)⁻¹ := by rw [← hNM]; field_simp
  rw [← hN, ← hM, e1, eN, eM, ef]
  clear eN eM ef e1 hNM hNM0 N0 M0
  field_simp
  rw [hN, hM]
  linear_combination 4 * (p * z ^ 2 + r) * h2 + 4 * p ^ 2 * (b * z * r ^ 2 + p ^ 2 * k * z ^ 2 + p * k * r) * h1

/-- `p (c + d x)^(2/3) / (e + f x)^(1/3)`. -/
theorem hasDerivAt_complex_cube_root_squared_quotient {c d e f p t : ℂ}
    (hv : c + d * t ∈ Complex.slitPlane) (hw : e + f * t ∈ Complex.slitPlane) :
    HasDerivAt (fun x => p * ((c + d * x) ^ (3⁻¹ : ℂ)) ^ 2 * ((e + f * x) ^ (3⁻¹ : ℂ))⁻¹)
      (p * ((c + d * t) ^ (3⁻¹ : ℂ)) ^ 2 * ((e + f * t) ^ (3⁻¹ : ℂ))⁻¹ *
        (3⁻¹ * (2 * d * (e + f * t) - f * (c + d * t)) * ((c + d * t) * (e + f * t))⁻¹)) t := by
  have lin (z m : ℂ) : HasDerivAt (fun x => z + m * x) m t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add z
  obtain ⟨-, z0, dz⟩ := complex_third_power_and_derivative (lin c d) hv
  obtain ⟨-, r0, dr⟩ := complex_third_power_and_derivative (lin e f) hw
  have v0 := Complex.slitPlane_ne_zero hv
  have w0 := Complex.slitPlane_ne_zero hw
  refine (((dz.fun_pow 2).const_mul p).fun_mul (dr.fun_inv r0)).congr_deriv ?_
  dsimp only at z0 r0 ⊢
  generalize (c + d * t) ^ (3⁻¹ : ℂ) = z at *
  generalize (e + f * t) ^ (3⁻¹ : ℂ) = r at *
  generalize c + d * t = v at *
  generalize e + f * t = w at *
  push_cast
  field_simp
  ring

/-- `p (c + d x)^(2/3) - (e + f x)^(1/3)` and its derivative. -/
theorem hasDerivAt_complex_cube_root_squared_difference {c d e f p t : ℂ}
    (hv : c + d * t ∈ Complex.slitPlane) (hw : e + f * t ∈ Complex.slitPlane) :
    HasDerivAt (fun x => p * ((c + d * x) ^ (3⁻¹ : ℂ)) ^ 2 - (e + f * x) ^ (3⁻¹ : ℂ))
      (p * (2 * (c + d * t) ^ (3⁻¹ : ℂ) * (3⁻¹ * (c + d * t) ^ (3⁻¹ : ℂ) * (c + d * t)⁻¹ * d)) -
        3⁻¹ * (e + f * t) ^ (3⁻¹ : ℂ) * (e + f * t)⁻¹ * f) t := by
  have lin (z m : ℂ) : HasDerivAt (fun x => z + m * x) m t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add z
  have dz := (complex_third_power_and_derivative (lin c d) hv).2.2
  have dr := (complex_third_power_and_derivative (lin e f) hw).2.2
  exact (((dz.fun_pow 2).const_mul p).fun_sub dr).congr_deriv (by norm_num)

/-- The antiderivative of `1/((a + b x) (c + d x)^(1/3) (e + f x)^(1/3))` over ℂ, off the cuts of its two logarithms and its
arctangent. Here `p` is any cube root of `b (b e - a f)/(b c - a d)^2`. -/
theorem hasDerivAt_complex_cube_root_squared_linear_quotient {a b c d e f p s t : ℂ}
    (hu : a + b * t ∈ Complex.slitPlane) (hv : c + d * t ∈ Complex.slitPlane) (hw : e + f * t ∈ Complex.slitPlane)
    (hrel : 2 * b * d * e - b * c * f - a * d * f = 0) (hp : p ^ 3 * (b * c - a * d) ^ 2 = b * (b * e - a * f))
    (p0 : p ≠ 0) (b0 : b ≠ 0) (d0 : d ≠ 0) (k0 : b * c - a * d ≠ 0) (hs : s ^ 2 = 3)
    (hA : 1 + ((1 + 2 * (p * ((c + d * t) ^ (3⁻¹ : ℂ)) ^ 2 * ((e + f * t) ^ (3⁻¹ : ℂ))⁻¹)) * s⁻¹) ^ 2 ∈ Complex.slitPlane)
    (hL : p * ((c + d * t) ^ (3⁻¹ : ℂ)) ^ 2 - (e + f * t) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun x => (2 * p * (b * c - a * d))⁻¹ * -Complex.log (a + b * x) + (2 * p * (b * c - a * d))⁻¹ *
          (-s * ComplexFunctions.arctan ((1 + 2 * (p * ((c + d * x) ^ (3⁻¹ : ℂ)) ^ 2 * ((e + f * x) ^ (3⁻¹ : ℂ))⁻¹)) * s⁻¹)) +
        3 * (4 * p * (b * c - a * d))⁻¹ * Complex.log (p * ((c + d * x) ^ (3⁻¹ : ℂ)) ^ 2 - (e + f * x) ^ (3⁻¹ : ℂ)))
      (((a + b * t) * (c + d * t) ^ (3⁻¹ : ℂ) * (e + f * t) ^ (3⁻¹ : ℂ))⁻¹) t := by
  have lin (z m : ℂ) : HasDerivAt (fun x => z + m * x) m t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add z
  obtain ⟨z3, z0, -⟩ := complex_third_power_and_derivative (lin c d) hv
  obtain ⟨r3, r0, -⟩ := complex_third_power_and_derivative (lin e f) hw
  have dA := ((Toolkit.ArctanDerivativeLaws.complex_away_from_log_cut HeadInterpretation.none).arctan _ hA).comp t
    (((hasDerivAt_complex_cube_root_squared_quotient (p := p) hv hw).const_mul 2 |>.const_add 1).mul_const s⁻¹)
  have dU := (Complex.hasDerivAt_log hu).comp t (lin a b)
  have dL := (Complex.hasDerivAt_log hL).comp t (hasDerivAt_complex_cube_root_squared_difference hv hw)
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  refine ((dU.fun_neg.const_mul (2 * p * (b * c - a * d))⁻¹).add ((dA.const_mul (-s)).const_mul (2 * p * (b * c - a * d))⁻¹)
    |>.add (dL.const_mul (3 * (4 * p * (b * c - a * d))⁻¹))).congr_deriv ?_
  have hA0 := Complex.slitPlane_ne_zero hA
  have hf : f * b = 2 * d * (b * c - a * d) * p ^ 3 := mul_right_cancel₀ k0 (by linear_combination -2 * d * hp - b * hrel)
  have h1 : b * (c + d * t) - d * (a + b * t) = b * c - a * d := by ring
  have h2 : b ^ 2 * (e + f * t) = (b * c - a * d) * p ^ 3 * (2 * b * (c + d * t) - (b * c - a * d)) := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero d0) ?_
    linear_combination b * hrel + (2 * b * d * t + b * c + a * d) * hf
  dsimp only at z3 z0 r3 r0
  generalize b * c - a * d = k at *
  generalize (c + d * t) ^ (3⁻¹ : ℂ) = z at *
  generalize (e + f * t) ^ (3⁻¹ : ℂ) = r at *
  generalize c + d * t = v at *
  generalize e + f * t = w at *
  have u0 := Complex.slitPlane_ne_zero hu
  generalize a + b * t = u at *
  subst z3 r3
  have eq : 1 + ((1 + 2 * (p * z ^ 2 * r⁻¹)) * s⁻¹) ^ 2 = 4 * 3⁻¹ * ((p ^ 2 * z ^ 4 + p * z ^ 2 * r + r ^ 2) * (r ^ 2)⁻¹) := by
    rw [mul_pow, inv_pow, hs]
    field_simp
    ring
  rw [eq] at hA0 ⊢
  have n1 : p ^ 2 * z ^ 4 + p * z ^ 2 * r + r ^ 2 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hA0)
  have n2 := Complex.slitPlane_ne_zero hL
  rw [← cube_root_squared_linear_quotient_value h1 h2 hf p0 b0 d0 k0 u0 r0 z0]
  generalize p * z ^ 2 * r⁻¹ * (3⁻¹ * (2 * d * r ^ 3 - f * z ^ 3) * (z ^ 3 * r ^ 3)⁻¹) = Y'
  field_simp
  ring

/-- `p (c + d x)^(2/3) - (e + f x)^(1/3)` is not constant near any point. -/
theorem complex_cube_root_squared_difference_varies {c d e f p t : ℂ} (p0 : p ≠ 0) (d0 : d ≠ 0) (f0 : f ≠ 0)
    (hv : ∀ᶠ v in 𝓝 t, c + d * v ∈ Complex.slitPlane) (hw : ∀ᶠ v in 𝓝 t, e + f * v ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t fun v => p * ((c + d * v) ^ (3⁻¹ : ℂ)) ^ 2 - (e + f * v) ^ (3⁻¹ : ℂ) := by
  have lin (z m v : ℂ) : HasDerivAt (fun x => z + m * x) m v := by
    simpa only [mul_one] using ((hasDerivAt_id' v).const_mul m).const_add z
  have D := (hv.and hw).mono fun v h => hasDerivAt_complex_cube_root_squared_difference (p := p) h.1 h.2
  refine .of_not_eventually_const (D.mono fun v h => h.differentiableAt) fun hc => ?_
  have k : 8 * p ^ 3 * d ^ 3 * f ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 p0)) (pow_ne_zero 3 d0)) (pow_ne_zero 2 f0)
  refine (hasNonzeroDerivativeNear_of_quadratic (t := t) (f := fun v => 8 * p ^ 3 * d ^ 3 * (e + f * v) ^ 2 - f ^ 3 * (c + d * v))
    (a := 8 * p ^ 3 * d ^ 3 * e ^ 2 - f ^ 3 * c) (b := 16 * p ^ 3 * d ^ 3 * e * f - f ^ 3 * d) k fun v => by ring).not_const 0 ?_
  filter_upwards [eventually_eventually_nhds.2 hc, D, hv, hw] with v h1 h2 h3 h4
  have e1 := h2.unique ((hasDerivAt_const v _).congr_of_eventuallyEq h1)
  obtain ⟨z3, z0, -⟩ := complex_third_power_and_derivative (lin c d v) h3
  obtain ⟨r3, r0, -⟩ := complex_third_power_and_derivative (lin e f v) h4
  dsimp only at z3 z0 r3 r0
  generalize (c + d * v) ^ (3⁻¹ : ℂ) = z at *
  generalize (e + f * v) ^ (3⁻¹ : ℂ) = r at *
  rw [← z3, ← r3] at e1 ⊢
  field_simp at e1
  have e2 : 2 * p * d * r ^ 2 = f * z := by linear_combination e1
  linear_combination ((2 * p * d * r ^ 2) ^ 2 + 2 * p * d * r ^ 2 * (f * z) + (f * z) ^ 2) * e2

/-- The arctangent test of the squared cube-root quotient is not constant near any point where `2 d (e + f x) ≠ f (c + d x)`. -/
theorem complex_cube_root_squared_quotient_varies {c d e f p s t : ℂ} (p0 : p ≠ 0) (s0 : s ≠ 0)
    (hv : ∀ᶠ v in 𝓝 t, c + d * v ∈ Complex.slitPlane) (hw : ∀ᶠ v in 𝓝 t, e + f * v ∈ Complex.slitPlane)
    (h : ∀ᶠ v in 𝓝 t, 2 * d * (e + f * v) - f * (c + d * v) ≠ 0) :
    HasNonzeroDerivativeNear t fun v =>
      1 + ((1 + 2 * (p * ((c + d * v) ^ (3⁻¹ : ℂ)) ^ 2 * ((e + f * v) ^ (3⁻¹ : ℂ))⁻¹)) * s⁻¹) ^ 2 := by
  have D := (hv.and hw).mono fun v h =>
    ((hasDerivAt_complex_cube_root_squared_quotient (p := p) h.1 h.2).const_mul 2 |>.const_add 1).mul_const s⁻¹
  refine .one_add_sq (D.mono fun v h => h.differentiableAt) fun hc => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := ((eventually_eventually_nhds.2 hc).and (D.and (hv.and (hw.and h)))).self_of_nhds
  have power_ne {u : ℂ} (hu : u ∈ Complex.slitPlane) : u ^ (3⁻¹ : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hu))
  exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero p0 (pow_ne_zero 2 (power_ne h3)))
    (inv_ne_zero (power_ne h4))) (mul_ne_zero (mul_ne_zero (by norm_num) h5) (inv_ne_zero (mul_ne_zero
      (Complex.slitPlane_ne_zero h3) (Complex.slitPlane_ne_zero h4)))))) (inv_ne_zero s0)
    (h2.unique ((hasDerivAt_const t _).congr_of_eventuallyEq h1))

end OSR.Toolkit
