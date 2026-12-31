module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import OSR.Core.Expr
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Basic
import OSR.Core.FractionalEntry

@[expose] public noncomputable section

/-! Real repeated square roots and the two clipped affine coordinates. -/

namespace OSR.Toolkit
open Filter Topology

/-- A primitive on either side of a fold contributes on its own half-line.
At the fold the sum is differentiable when the two derivatives agree there. -/
theorem hasDerivAt_sum_clipped {L R : ℝ → ℝ} {l r a x : ℝ}
    (hl : HasDerivAt L l (min x a)) (hr : HasDerivAt R r (max x a))
    (he : x = a → l = r) :
    HasDerivAt (fun y => L (min y a) + R (max y a)) (if x ≤ a then l else r) x := by
  rcases lt_trichotomy x a with hx | rfl | hx
  · rw [min_eq_left hx.le] at hl
    rw [ite_eq_left hx.le]
    apply (hl.add_const (R a)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    change y < a at hy
    simp [min_eq_left hy.le, max_eq_right hy.le]
  · simp only [min_self, max_self] at hl hr
    rw [ite_eq_left le_rfl]
    have hR := hr.congr_deriv (he rfl).symm
    have h₁ : HasDerivWithinAt (fun y => L (min y x) + R (max y x)) l (Set.Iic x) x :=
      (hl.add_const (R x)).hasDerivWithinAt.congr_of_mem (by
        intro y hy
        change L (min y x) + R (max y x) = L y + R x
        rw [min_eq_left hy, max_eq_right hy]) (by exact le_rfl)
    have h₂ : HasDerivWithinAt (fun y => L (min y x) + R (max y x)) l (Set.Ici x) x :=
      (hR.const_add (L x)).hasDerivWithinAt.congr_of_mem (by
        intro y hy
        change L (min y x) + R (max y x) = L x + R y
        rw [min_eq_right hy, max_eq_left hy]) (by exact le_rfl)
    have hU : Set.Iic x ∪ Set.Ici x = Set.univ := by
      ext y
      simp [le_total]
    rw [← hasDerivWithinAt_univ, ← hU]
    exact h₁.union h₂
  · rw [max_eq_left hx.le] at hr
    rw [ite_eq_right (not_le_of_gt hx)]
    apply (hr.const_add (L a)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    change a < y at hy
    simp [min_eq_right hy.le, max_eq_left hy.le]

/-- On each side of the repeated root the real square root is affine. -/
theorem sqrt_quadratic_at_repeated_root {a b c x : ℝ} (hc : 0 < c)
    (hD : b ^ 2 - 4 * a * c = 0) :
    Real.sqrt (a + b * x + c * x ^ 2) = Real.sqrt c * |x - (-b / (2 * c))| := by
  have h : a + b * x + c * x ^ 2 = c * (x - (-b / (2 * c))) ^ 2 := by
    field_simp [ne_of_gt hc]
    linear_combination -hD
  rw [h, Real.sqrt_mul hc.le, Real.sqrt_sq_eq_abs]

end OSR.Toolkit


namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev foldV : String → Expr := .var
abbrev foldA : Expr → Expr → Expr := .app2 .add
abbrev foldM : Expr → Expr → Expr := .app2 .mul
abbrev foldS : Expr → Expr → Expr := .app2 .sub
abbrev foldD : Expr → Expr → Expr := .app2 .div
abbrev foldRoot (e : Expr) : Expr := .app2 .root e (.int 2)
abbrev foldDisc : Expr := foldS (.pow (foldV "b") (.int 2))
  (foldM (foldM (.int 4) (foldV "a")) (foldV "c"))
abbrev foldCenter : Expr := foldD (.app1 .neg (foldV "b")) (foldM (.int 2) (foldV "c"))
abbrev foldOffset (u : Expr) : Expr := foldA (foldV "d") (foldM (foldV "e") u)
abbrev foldLCoord : Expr := foldD (foldS (foldA (foldV "x") foldCenter)
  (.app1 .abs (foldS (foldV "x") foldCenter))) (.int 2)
abbrev foldRCoord : Expr := foldD (foldA (foldA (foldV "x") foldCenter)
  (.app1 .abs (foldS (foldV "x") foldCenter))) (.int 2)

end OSR.Rubi
