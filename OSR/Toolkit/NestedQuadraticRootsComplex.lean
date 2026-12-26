module

public import OSR.Interp
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.NestedQuadraticRoots
import Mathlib.Analysis.Complex.OpenMapping
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Square-root cuts on the complex nested quadratic domain -/

namespace OSR.Toolkit

open Filter Topology OSR.Calculus

/-- A locally nonconstant holomorphic function cannot stay in the slit plane
with zero adjoined and attain zero at an interior point. -/
theorem slitPlane_of_eventually_slitPlane_or_zero {u : ℂ → ℂ} {t : ℂ}
    (hd : ∀ᶠ z in 𝓝 t, DifferentiableAt ℂ u z) (hn : ¬∀ᶠ z in 𝓝 t, u z = u t)
    (h : ∀ᶠ z in 𝓝 t, u z ∈ Complex.slitPlane ∨ u z = 0) : u t ∈ Complex.slitPlane := by
  refine h.self_of_nhds.resolve_right fun h0 => ?_
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have hD : DifferentiableOn ℂ u (Metric.ball t r) := fun z hz => (hball z hz).differentiableWithinAt
  have ha : AnalyticAt ℂ u t := hD.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hopen := (AnalyticAt.eventually_constant_or_nhds_le_map_nhds ha).resolve_left hn
  have hu : ∀ᶠ z : ℂ in 𝓝 0, z ∈ Complex.slitPlane ∨ z = 0 := by
    rw [← h0]
    apply hopen
    rw [Filter.mem_map]
    exact h.mono fun z hz => hz.imp_right (fun hz0 => hz0.trans h0.symm)
  obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff_ball.1 hu
  have hneg := he' (-((e / 2 : ℝ) : ℂ)) (by simpa [Metric.mem_ball, dist_zero_right, abs_of_pos he] using half_lt_self he)
  have hx := half_pos he
  simp [Complex.mem_slitPlane_iff, hx.ne', hx.not_gt, he.ne'] at hneg

private theorem nested_frequently_ne_zero (t : ℂ) : ∀ᶠ z in 𝓝[≠] t, z ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | h
  · exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)

abbrev nestedComplexS (c d x : ℂ) : ℂ := ComplexFunctions.sqrt (c + d * x ^ 2)

abbrev nestedComplexR (a b c d x : ℂ) : ℂ := ComplexFunctions.sqrt (a + b * nestedComplexS c d x)

theorem nested_complex_inner_slit {c d t : ℂ} (hd : d ≠ 0)
    (hn : ∀ᶠ z in 𝓝 t, c + d * z ^ 2 ∈ Complex.slitPlane ∨ c + d * z ^ 2 = 0) :
    c + d * t ^ 2 ∈ Complex.slitPlane := by
  refine slitPlane_of_eventually_slitPlane_or_zero (u := fun x => c + d * x ^ 2)
    (.of_forall fun x => (hasDerivAt_const_add_mul_square c d x).differentiableAt) (fun hc => ?_) hn
  obtain ⟨x, hx, hconst⟩ := ((nested_frequently_ne_zero t).and
    (nhdsWithin_le_nhds (eventually_eventually_nhds.2 hc))).exists
  have H := (hasDerivAt_const_add_mul_square c d x).unique ((hasDerivAt_const x _).congr_of_eventuallyEq hconst)
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hd) hx) H

theorem hasDerivAt_nestedComplexS {c d x : ℂ} (hS : c + d * x ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (nestedComplexS c d) (d * x / nestedComplexS c d x) x := by
  have h0 := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hS)
  have h := (complex_root_sq_eq_and_hasDerivAt _ ⟨intValue_complex_two, .inl hS⟩ h0).2
  refine (h.comp x (hasDerivAt_const_add_mul_square c d x)).congr_deriv ?_
  change (2 * nestedComplexS c d x)⁻¹ * (2 * d * x) = _
  field_simp

theorem nested_complex_outer_slit {a b c d t : ℂ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hS : ∀ᶠ x in 𝓝 t, c + d * x ^ 2 ∈ Complex.slitPlane)
    (hR : ∀ᶠ x in 𝓝 t, a + b * nestedComplexS c d x ∈ Complex.slitPlane ∨ a + b * nestedComplexS c d x = 0) :
    a + b * nestedComplexS c d t ∈ Complex.slitPlane := by
  refine slitPlane_of_eventually_slitPlane_or_zero (u := fun x => a + b * nestedComplexS c d x)
    (hS.mono fun x hx => (((hasDerivAt_nestedComplexS hx).const_mul b).const_add a).differentiableAt) (fun hc => ?_) hR
  obtain ⟨x, hx, hSx, hconst⟩ := ((nested_frequently_ne_zero t).and (nhdsWithin_le_nhds
    (hS.and (eventually_eventually_nhds.2 hc)))).exists
  have H := (((hasDerivAt_nestedComplexS hSx).const_mul b).const_add a).unique
    ((hasDerivAt_const x _).congr_of_eventuallyEq hconst)
  exact (mul_ne_zero hb (div_ne_zero (mul_ne_zero hd hx) ((complex_sqrt_eq_zero _).not.mpr
    (Complex.slitPlane_ne_zero hSx)))) H

theorem hasDerivAt_nestedComplexR {a b c d x : ℂ} (hS : c + d * x ^ 2 ∈ Complex.slitPlane)
    (hR : a + b * nestedComplexS c d x ∈ Complex.slitPlane) :
    HasDerivAt (nestedComplexR a b c d) (b * d * x / (2 * nestedComplexS c d x * nestedComplexR a b c d x)) x := by
  have h0 := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hR)
  have h := (complex_root_sq_eq_and_hasDerivAt _ ⟨intValue_complex_two, .inl hR⟩ h0).2
  refine (h.comp x (((hasDerivAt_nestedComplexS hS).const_mul b).const_add a)).congr_deriv ?_
  change (2 * nestedComplexR a b c d x)⁻¹ * (b * (d * x / nestedComplexS c d x)) = _
  ring

end OSR.Toolkit
