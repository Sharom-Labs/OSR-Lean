module

public import OSR.Interp
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Derivatives of the hyperbolic tangent, cotangent, and inverse tangent. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.RealDerivatives

section
open Filter Topology Set

theorem hasStrictDerivAt_coth {x : ℝ} (hx : Real.sinh x ≠ 0) :
    HasStrictDerivAt RealFunctions.coth (-1 / Real.sinh x ^ 2) x := by
  have heq : RealFunctions.coth = fun y => Real.cosh y / Real.sinh y := by
    funext y
    simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv, mul_comm]
  rw [heq]
  refine ((Real.hasStrictDerivAt_cosh x).div (Real.hasStrictDerivAt_sinh x) hx).congr_deriv ?_
  have h := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith [sq (Real.sinh x), sq (Real.cosh x)]

end

end OSR.RealDerivatives

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- `d/dw tanh (a + b w) = b / cosh² (a + b w)`. -/
theorem hasDerivAt_tanh_linear (a b t : ℝ) :
    HasDerivAt (fun w => Real.tanh (a + b * w)) (b / Real.cosh (a + b * t) ^ 2) t := by
  have hl : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hc : Real.cosh (a + b * t) ≠ 0 := (Real.cosh_pos _).ne'
  have h := ((Real.hasDerivAt_sinh (a + b * t)).div (Real.hasDerivAt_cosh (a + b * t)) hc).comp t hl
  have hf : (fun w => Real.tanh (a + b * w)) = (fun w => Real.sinh (a + b * w) / Real.cosh (a + b * w)) := by
    funext w; rw [Real.tanh_eq_sinh_div_cosh]
  rw [hf]
  refine h.congr_deriv ?_
  have hcs := Real.cosh_sq_sub_sinh_sq (a + b * t)
  field_simp
  linear_combination b * hcs

/-- `d/dw coth (a + b w) = -b / sinh² (a + b w)` where `sinh (a + b w) ≠ 0`. -/
theorem hasDerivAt_coth_linear (a b t : ℝ) (hs : Real.sinh (a + b * t) ≠ 0) :
    HasDerivAt (fun w => RealFunctions.coth (a + b * w)) (-b / Real.sinh (a + b * t) ^ 2) t := by
  have hl : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have h := ((Real.hasDerivAt_cosh (a + b * t)).div (Real.hasDerivAt_sinh (a + b * t)) hs).comp t hl
  have hev : (fun w => Real.cosh (a + b * w) / Real.sinh (a + b * w)) =ᶠ[𝓝 t] (fun w => RealFunctions.coth (a + b * w)) := by
    have hcont : ContinuousAt (fun w => Real.sinh (a + b * w)) t := by fun_prop
    filter_upwards [hcont.eventually_ne hs] with w hw
    have hc : Real.cosh (a + b * w) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh]
    field_simp
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hcs := Real.cosh_sq_sub_sinh_sq (a + b * t)
  field_simp
  linear_combination -b * hcs

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem hasDerivAt_artanh_of_mem {x : ℝ} (hl : -1 < x) (hr : x < 1) :
    HasDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have heq : (fun y => 1 / 2 * Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x] Real.artanh := by
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 - x := by linarith
  have hd := ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) hq.ne'
  have hlog := (Real.hasDerivAt_log (div_pos hp hq).ne').comp x hd
  refine (((hlog.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq heq.symm).congr_deriv ?_)
  have hn : 1 - x ^ 2 ≠ 0 := by nlinarith
  simp only [id_eq]
  field_simp [hp.ne', hq.ne', hn]
  ring

end

end OSR.Toolkit
