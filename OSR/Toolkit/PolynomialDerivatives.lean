module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.FractionalPower.Semantics
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Values and derivatives of linear and quadratic polynomials. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem linear_eq_remainder_add_ratio_mul_linear (a b c d y : 𝕜) (hb : b ≠ 0) :
    c + d*y = (c - a*(d*b⁻¹)) + d*b⁻¹*(a+b*y) := by
  field_simp
  ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem hasDerivAt_const_add_mul_variable {𝕜 : Type} [NontriviallyNormedField 𝕜] (a b t : 𝕜) :
    HasDerivAt (fun w => a + b * w) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem hasDerivAt_real_linear (a b t : ℝ) :
    HasDerivAt (fun x => a + b*x) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

theorem eventually_pos_of_continuousAt {f : ℝ → ℝ} {t : ℝ}
    (h : ContinuousAt f t) (p : 0 < f t) : ∀ᶠ u in 𝓝 t, 0 < f u :=
  h.eventually (Ioi_mem_nhds p)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem linear_inverse_apply_linear (a b u : ℝ) (hb : b≠0) : -(a*b⁻¹)+(a+b*u)*b⁻¹ = u := by
  field_simp
  ring

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

theorem hasDerivAt_real_even_quadratic (d e t : ℝ) : HasDerivAt (fun w => d+e*w^2) (2*e*t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul e).const_add d).congr_deriv
  simp
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem hasDerivAt_quadratic_trinomial (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  convert (((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c) using 1; ring

end

end OSR.Toolkit
