module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Section 5.3: the derivative of `arctan(1 / f)` -/

namespace OSR.Rubi.Section05_03

section
open OSR OSR.Calculus

/-- Reciprocal arccotangent derivative, valid on both open components. -/
theorem hasDerivAt_real_arctan_inv {f : ℝ → ℝ} {v t : ℝ} (hd : HasDerivAt f v t) (nz : f t ≠ 0) :
    HasDerivAt (fun x => Real.arctan (f x)⁻¹) (-v / (1 + f t ^ 2)) t := by
  apply ((Real.hasDerivAt_arctan' _).comp t (hd.inv nz)).congr_deriv
  have p : 1 + (f t)⁻¹ ^ 2 ≠ 0 := by positivity
  have q : 1 + f t ^ 2 ≠ 0 := by positivity
  change (1 + (f t)⁻¹ ^ 2)⁻¹ * (-v / f t^2) = -v / (1 + f t^2)
  rw [inv_mul_eq_iff_eq_mul₀ p]
  field_simp [nz,q]
  all_goals ring

end

end OSR.Rubi.Section05_03
