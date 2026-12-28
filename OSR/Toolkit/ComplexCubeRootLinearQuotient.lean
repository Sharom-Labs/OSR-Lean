module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.ComplexCubeRootQuotient
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SquareRootRatio

@[expose] public section

/-!
# Cube roots of two linear forms over a third linear form, over ℂ

The antiderivative of `1/((a + b x)^(1/3) (c + d x)^(2/3) (e + f x))` off the cuts of its two logarithms and its
arctangent, and the proof that the argument of the second logarithm is not constant near any point.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The derivative of the result of 1.1.1.3 #21, with `r = (a + b x)^(1/3)`, `z = (c + d x)^(1/3)`, `w = e + f x`,
`δ = d e - c f`, `ε = b e - a f`, and `ρ = a d - b c`. -/
theorem cube_root_linear_quotient_value {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {q b d f r z w δ ε ρ : 𝕜}
    (hq : q ^ 3 * ε = δ) (δ0 : δ ≠ 0) (r0 : r ≠ 0) (z0 : z ≠ 0) (ρ0 : ρ ≠ 0)
    (h1 : δ * r ^ 3 - ε * z ^ 3 = ρ * w) (h2 : d * r ^ 3 - b * z ^ 3 = ρ) (h3 : δ * b - ε * d = ρ * f)
    (n1 : q ^ 2 * r ^ 2 + q * r * z + z ^ 2 ≠ 0) (n2 : q * r - z ≠ 0) :
    q * δ⁻¹ * (-(3 * 2⁻¹) * (z ^ 2 * (q ^ 2 * r ^ 2 + q * r * z + z ^ 2)⁻¹) *
        (q * r * z⁻¹ * (3⁻¹ * (b * z ^ 3 - d * r ^ 3) * (r ^ 3 * z ^ 3)⁻¹))) + q * (2 * δ)⁻¹ * (f * w⁻¹) +
      -(3 * q * (2 * δ)⁻¹ * ((q * r - z)⁻¹ * (q * (3⁻¹ * r * (r ^ 3)⁻¹ * b) - 3⁻¹ * z * (z ^ 3)⁻¹ * d))) =
      (r * z ^ 2 * w)⁻¹ := by
  subst hq
  have q0 : q ≠ 0 := by rintro rfl; simp at δ0
  have ε0 := right_ne_zero_of_mul δ0
  have ew : w = ε * ((q ^ 2 * r ^ 2 + q * r * z + z ^ 2) * (q * r - z)) / ρ := by
    rw [eq_div_iff ρ0]; linear_combination -h1
  have ef : f = (q ^ 3 * ε * b - ε * d) / ρ := by rw [eq_div_iff ρ0]; linear_combination -h3
  have e2 : b * z ^ 3 - d * r ^ 3 = -ρ := by linear_combination -h2
  obtain ⟨N, hN⟩ : ∃ N, N = q ^ 2 * r ^ 2 + q * r * z + z ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = q * r - z := ⟨_, rfl⟩
  rw [← hN] at n1 ew ⊢
  rw [← hM] at n2 ew ⊢
  rw [ew, ef, e2]
  clear ew ef e2 h1 h3
  field_simp
  rw [hN, hM, ← h2]
  ring

/-- The antiderivative of `1/((a + b x)^(1/3) (c + d x)^(2/3) (e + f x))` over ℂ, off the cuts of its two logarithms
and its arctangent. Here `q` is any cube root of `(d e - c f)/(b e - a f)`. -/
theorem hasDerivAt_complex_cube_root_linear_quotient {a b c d e f q s t : ℂ}
    (hu : a + b * t ∈ Complex.slitPlane) (hv : c + d * t ∈ Complex.slitPlane) (hw : e + f * t ∈ Complex.slitPlane)
    (hq : q ^ 3 * (b * e - a * f) = d * e - c * f) (hδ : d * e - c * f ≠ 0) (hρ : b * c ≠ a * d) (hs : s ^ 2 = 3)
    (hA : 1 + ((1 + 2 * (q * (a + b * t) ^ (3⁻¹ : ℂ) * ((c + d * t) ^ (3⁻¹ : ℂ))⁻¹)) * s⁻¹) ^ 2 ∈ Complex.slitPlane)
    (hL : q * (a + b * t) ^ (3⁻¹ : ℂ) - (c + d * t) ^ (3⁻¹ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun x => q * (d * e - c * f)⁻¹ *
          (-s * ComplexFunctions.arctan ((1 + 2 * (q * (a + b * x) ^ (3⁻¹ : ℂ) * ((c + d * x) ^ (3⁻¹ : ℂ))⁻¹)) * s⁻¹)) +
        q * (2 * (d * e - c * f))⁻¹ * Complex.log (e + f * x) +
        -(3 * q * (2 * (d * e - c * f))⁻¹ * Complex.log (q * (a + b * x) ^ (3⁻¹ : ℂ) - (c + d * x) ^ (3⁻¹ : ℂ))))
      (((a + b * t) ^ (3⁻¹ : ℂ) * ((c + d * t) ^ (3⁻¹ : ℂ)) ^ 2 * (e + f * t))⁻¹) t := by
  have lin (z m : ℂ) : HasDerivAt (fun x => z + m * x) m t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add z
  have hY := (complex_third_power_quotient (lin a b) (lin c d) hu hv (q := q)).2
  obtain ⟨r3, r0, dr⟩ := complex_third_power_and_derivative (lin a b) hu
  obtain ⟨z3, z0, dz⟩ := complex_third_power_and_derivative (lin c d) hv
  dsimp only at hY r3 r0 dr z3 z0 dz
  have dA := ((Toolkit.ArctanDerivativeLaws.complex_away_from_log_cut HeadInterpretation.none).arctan _ hA).comp t
    (((hY.const_mul 2).const_add 1).mul_const s⁻¹)
  have dW := (Complex.hasDerivAt_log hw).comp t (lin e f)
  have dL := (Complex.hasDerivAt_log hL).comp t ((dr.const_mul q).fun_sub dz)
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  refine (((dA.const_mul (-s)).const_mul (q * (d * e - c * f)⁻¹)).add (dW.const_mul (q * (2 * (d * e - c * f))⁻¹))
    |>.add (dL.const_mul (3 * q * (2 * (d * e - c * f))⁻¹)).fun_neg).congr_deriv ?_
  have w0 := Complex.slitPlane_ne_zero hw
  have n2 := Complex.slitPlane_ne_zero hL
  have hA0 := Complex.slitPlane_ne_zero hA
  have ρ0 : a * d - b * c ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  have h1 : (d * e - c * f) * (a + b * t) - (b * e - a * f) * (c + d * t) = (a * d - b * c) * (e + f * t) := by ring
  have h2 : d * (a + b * t) - b * (c + d * t) = a * d - b * c := by ring
  have h3 : (d * e - c * f) * b - (b * e - a * f) * d = (a * d - b * c) * f := by ring
  generalize e + f * t = w at *
  generalize (a + b * t) ^ (3⁻¹ : ℂ) = r at *
  generalize (c + d * t) ^ (3⁻¹ : ℂ) = z at *
  generalize a + b * t = u at *
  generalize c + d * t = v at *
  subst r3 z3
  have eq : 1 + ((1 + 2 * (q * r * z⁻¹)) * s⁻¹) ^ 2 = 4 * 3⁻¹ * ((q ^ 2 * r ^ 2 + q * r * z + z ^ 2) * (z ^ 2)⁻¹) := by
    rw [mul_pow, inv_pow, hs]
    field_simp
    ring
  rw [eq] at hA0 ⊢
  have n1 : q ^ 2 * r ^ 2 + q * r * z + z ^ 2 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hA0)
  rw [← cube_root_linear_quotient_value hq hδ r0 z0 ρ0 h1 h2 h3 n1 n2]
  generalize q * r * z⁻¹ * (3⁻¹ * (b * z ^ 3 - d * r ^ 3) * (r ^ 3 * z ^ 3)⁻¹) = Y'
  field_simp
  ring

/-- `q (a + b x)^(1/3) - (c + d x)^(1/3)` is not constant near any point. -/
theorem complex_cube_root_difference_varies {a b c d q t : ℂ} (b0 : b ≠ 0) (d0 : d ≠ 0) (h : q ^ 3 * b ≠ d)
    (hu : ∀ᶠ v in 𝓝 t, a + b * v ∈ Complex.slitPlane) (hv : ∀ᶠ v in 𝓝 t, c + d * v ∈ Complex.slitPlane) :
    HasNonzeroDerivativeNear t fun v => q * (a + b * v) ^ (3⁻¹ : ℂ) - (c + d * v) ^ (3⁻¹ : ℂ) := by
  have lin (z m v : ℂ) : HasDerivAt (fun x => z + m * x) m v := by
    simpa only [mul_one] using ((hasDerivAt_id' v).const_mul m).const_add z
  have D : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => q * (a + b * v) ^ (3⁻¹ : ℂ) - (c + d * v) ^ (3⁻¹ : ℂ))
      (q * (3⁻¹ * (a + b * v) ^ (3⁻¹ : ℂ) * (a + b * v)⁻¹ * b) - 3⁻¹ * (c + d * v) ^ (3⁻¹ : ℂ) * (c + d * v)⁻¹ * d) v := by
    filter_upwards [hu, hv] with v h1 h2
    exact ((complex_third_power_and_derivative (lin a b v) h1).2.2.const_mul q).fun_sub (complex_third_power_and_derivative (lin c d v) h2).2.2
  refine .of_not_eventually_const (D.mono fun v h => h.differentiableAt) fun hc => ?_
  have k : b ^ 2 * d ^ 2 * (q ^ 3 * b - d) ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) (pow_ne_zero 2 d0)) (sub_ne_zero.2 h)
  refine (hasNonzeroDerivativeNear_of_quadratic (t := t) (f := fun v => q ^ 3 * b ^ 3 * (c + d * v) ^ 2 - d ^ 3 * (a + b * v) ^ 2)
    (a := q ^ 3 * b ^ 3 * c ^ 2 - d ^ 3 * a ^ 2) (b := 2 * (q ^ 3 * b ^ 3 * c * d - d ^ 3 * a * b)) k fun v => by ring).not_const 0 ?_
  filter_upwards [eventually_eventually_nhds.2 hc, D, hu, hv] with v h1 h2 h3 h4
  have e := h2.unique ((hasDerivAt_const v _).congr_of_eventuallyEq h1)
  obtain ⟨r3, r0, -⟩ := complex_third_power_and_derivative (lin a b v) h3
  obtain ⟨z3, z0, -⟩ := complex_third_power_and_derivative (lin c d v) h4
  dsimp only at r3 r0 z3 z0
  generalize (a + b * v) ^ (3⁻¹ : ℂ) = r at *
  generalize (c + d * v) ^ (3⁻¹ : ℂ) = z at *
  rw [← r3, ← z3] at e ⊢
  field_simp at e
  have e1 : q * b * z ^ 2 = d * r ^ 2 := by linear_combination e
  linear_combination ((q * b * z ^ 2) ^ 2 + q * b * z ^ 2 * (d * r ^ 2) + (d * r ^ 2) ^ 2) * e1

end OSR.Toolkit
