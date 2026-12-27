module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Core.Calculus
import OSR.Toolkit.HyperbolicDerivatives

@[expose] public section
noncomputable section

/-! # Section 7.3.7: the derivative of `artanh (c x / sqrt (a + c ^ 2 x ^ 2))`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `artanh(c x / sqrt(a + c^2 x^2))` has derivative `c / sqrt(a + c^2 x^2)`. -/
theorem Section07_03_07.hasDerivAt_artanh_linear_div_sqrt_quadratic {a c t : ℝ} (hQ : 0 < a + c ^ 2 * t ^ 2)
    (h1 : -1 < c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹)
    (h2 : c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹ < 1) :
    HasDerivAt (fun w => Real.artanh (c * w * (Real.sqrt (a + c ^ 2 * w ^ 2))⁻¹))
      (c * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹) t := by
  have hS0 : Real.sqrt (a + c ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hq : HasDerivAt (fun w => a + c ^ 2 * w ^ 2) (c ^ 2 * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (c ^ 2)).const_add a
    simpa using this
  have hS := (Real.hasDerivAt_sqrt hQ.ne').comp t hq
  have hU := ((hasDerivAt_id' t).const_mul c).mul (hS.inv hS0)
  have hA := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t hU
  refine hA.congr_deriv ?_
  have hS2 : Real.sqrt (a + c ^ 2 * t ^ 2) ^ 2 = a + c ^ 2 * t ^ 2 := Real.sq_sqrt hQ.le
  have hU2 : (c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
  have h1u : 1 - (c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹) ^ 2 =
      a * (Real.sqrt (a + c ^ 2 * t ^ 2) ^ 2)⁻¹ := by
    field_simp
    rw [hS2]; ring
  have ha : a ≠ 0 := by
    intro h
    have : 0 < 1 - (c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹) ^ 2 := by linarith
    rw [h1u, h, zero_mul] at this
    exact lt_irrefl 0 this
  simp only [Pi.inv_apply, Function.comp_apply]
  rw [h1u]
  generalize Real.sqrt (a + c ^ 2 * t ^ 2) = S at hS0 hS2 ⊢
  rw [hS2]
  have hQ' : a + c ^ 2 * t ^ 2 ≠ 0 := hQ.ne'
  field_simp
  ring

end

end OSR.Rubi
