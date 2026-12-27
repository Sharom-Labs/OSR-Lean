module

public import OSR.Interp
import OSR.Core.FractionalEntry
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.QuadraticRadicands

@[expose] public section
noncomputable section

/-! # Section 1.2.2.3: the square of a root, and bounds for its power -/

namespace OSR.Rubi.Section01_02_02_03

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem real_root_eq_of_eq_sq {u v : ℝ} (hv : 0 ≤ v) (h : u = v ^ 2) : FieldInterpretation.real.root u 2 = v := by
  change Real.sqrt u = v
  rw [h, Real.sqrt_sq hv]

theorem sq_and_fourth_power_bounds {v : ℝ} (h1 : 1 / 2 < v) (h2 : v < 2) :
    0 < v ∧ 1 / 4 < v ^ 2 ∧ v ^ 2 < 4 ∧ 1 / 16 < v ^ 4 ∧ v ^ 4 < 16 := by
  have h3 : 1 / 4 < v ^ 2 := by nlinarith
  have h4 : v ^ 2 < 4 := by nlinarith
  exact ⟨by linarith, h3, h4, by nlinarith, by nlinarith⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem sqrt_factors_mul_eq_sqrt_quartic_binomial {a c x : ℝ} (hc : c < 0) (ha : 0 < a) (h : 0 < a + c * x ^ 4) :
    0 < √(-(a * c)) + c * x ^ 2 ∧ 0 < √(-(a * c)) + -(c * x ^ 2) ∧
    √(√(-(a * c)) + c * x ^ 2) * √(√(-(a * c)) + -(c * x ^ 2)) =
      √(-c) * √(a + c * x ^ 4) := by
  have hc' : 0 < -c := by linarith
  have hd : 0 < -(a * c) := by nlinarith
  have hq := Real.sqrt_pos.2 hd
  have hq2 := Real.sq_sqrt hd.le
  generalize √(-(a * c)) = q at *
  have e : (q + c * x ^ 2) * (q + -(c * x ^ 2)) = (-c) * (a + c * x ^ 4) := by
    linear_combination hq2
  obtain ⟨h1, h2⟩ := Toolkit.both_pos_of_mul_pos_of_add_pos (by rw [e]; positivity) (by linarith :
    0 < (q + c * x ^ 2) + (q + -(c * x ^ 2)))
  refine ⟨h1, h2, ?_⟩
  rw [← Real.sqrt_mul h1.le, e, Real.sqrt_mul hc'.le]

end

end OSR.Rubi.Section01_02_02_03
