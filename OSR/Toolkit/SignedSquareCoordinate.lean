module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Toolkit.MathlibImports

/-! # Signed square-root coordinates over the full nonzero real line -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open Filter Topology

/-- `u/√|u|` has inverse `y ↦ y |y|`. Its inverse Jacobian uses `|y|`, not `y`. -/
theorem signed_square_coordinate_linear {a b v : ℝ} (h : a + b * v ≠ 0) :
    let u := a + b * v
    let y := u * (√|u|)⁻¹
    √|u| ≠ 0 ∧ y ≠ 0 ∧ y * |y| = u ∧
      HasStrictDerivAt (fun w => (a + b * w) * (√|a + b * w|)⁻¹) (b * 2⁻¹ * |y|⁻¹) v := by
  let f : ℝ → ℝ := fun w => a + b * w
  let g : ℝ → ℝ := fun w => f w * (√|f w|)⁻¹
  change √|f v| ≠ 0 ∧ g v ≠ 0 ∧ g v * |g v| = f v ∧
    HasStrictDerivAt g (b * 2⁻¹ * |g v|⁻¹) v
  have hf : HasStrictDerivAt f b v := by
    simpa [f] using (((hasStrictDerivAt_id v).const_mul b).const_add a)
  have hpos : ∀ z : ℝ, 0 < z → z * (√z)⁻¹ = √z := by
    intro z hz
    nth_rw 1 [← Real.sq_sqrt hz.le]
    rw [sq, mul_inv_cancel_right₀ (Real.sqrt_pos.2 hz).ne']
  have hneg : ∀ z : ℝ, z < 0 → z * (√(-z))⁻¹ = -√(-z) := by
    intro z hz
    calc
      _ = -((-z) * (√(-z))⁻¹) := by ring
      _ = _ := by rw [hpos (-z) (neg_pos.mpr hz)]
  by_cases hv : 0 < f v
  · have hr := (Real.sqrt_pos.2 hv).ne'
    simp only [show g v = √(f v) by simp [g, abs_of_pos hv, hpos _ hv], abs_of_pos hv, abs_of_pos (Real.sqrt_pos.2 hv)]
    refine ⟨hr, hr, by rw [← sq, Real.sq_sqrt hv.le], ?_⟩
    have hd := (Real.hasStrictDerivAt_sqrt hv.ne').comp v hf
    refine (hd.congr_deriv (by simp [div_eq_mul_inv, mul_inv]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [hf.hasDerivAt.continuousAt.eventually (lt_mem_nhds hv)] with w hw
    change 0 < f w at hw
    simp [g, Function.comp_def, abs_of_pos hw, hpos _ hw]
  · have hv : f v < 0 := lt_of_le_of_ne (le_of_not_gt hv) h
    have hp := neg_pos.mpr hv
    have hr := (Real.sqrt_pos.2 hp).ne'
    simp only [show g v = -√(-f v) by simp [g, abs_of_neg hv, hneg _ hv], abs_of_neg hv, abs_neg, abs_of_pos (Real.sqrt_pos.2 hp)]
    refine ⟨hr, neg_ne_zero.mpr hr, by rw [neg_mul, ← sq, Real.sq_sqrt hp.le, neg_neg], ?_⟩
    have hd := ((Real.hasStrictDerivAt_sqrt hp.ne').comp v hf.neg).neg
    refine (hd.congr_deriv (by simp [div_eq_mul_inv, mul_inv, Function.comp_def]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [hf.hasDerivAt.continuousAt.eventually (gt_mem_nhds hv)] with w hw
    change f w < 0 at hw
    simp [g, Function.comp_def, abs_of_neg hw, hneg _ hw]

end OSR.Toolkit
