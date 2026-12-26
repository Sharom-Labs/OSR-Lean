module

public import OSR.Interp
public import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Samples on the cut of a completed trigonometric square -/

namespace OSR.Toolkit

open OSR Filter Topology

local notation "a" => ((Real.pi : ℂ) / 4)

private theorem sample_root_lt_three : Real.sqrt 2 < 3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem reciprocal_sample_sec_eq_sqrt : ComplexFunctions.sec a = (Real.sqrt 2 : ℂ) := by
  rw [reciprocal_sample_sec]
  congr 1
  apply (inv_eq_iff_eq_inv).2
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem sample_trig_root_bounds : 0 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 := ⟨by positivity, sample_root_lt_three⟩

theorem sample_sec_square_near : ∀ᶠ x : ℂ in 𝓝 0,
    9 + -(6 * ComplexFunctions.sec (a + x)) + ComplexFunctions.sec (a + x) ^ 2 ≠ 0 := by
  have hc : ContinuousAt (fun x : ℂ => Complex.cos (a+x)) 0 :=
    Complex.continuous_cos.continuousAt.comp (continuousAt_id.const_add _)
  have hc0 : Complex.cos (a+0) ≠ 0 := by
    rw [add_zero, reciprocal_sample_cos]
    exact_mod_cast (show 0 < Real.sqrt 2 / 2 by positivity).ne'
  have hs : ContinuousAt (fun x : ℂ => ComplexFunctions.sec (a+x)) 0 := by
    simpa only [ComplexFunctions.sec, one_div] using hc.fun_inv₀ hc0
  have h0 : 9 + -(6 * ComplexFunctions.sec (a + 0)) + ComplexFunctions.sec (a + 0) ^ 2 ≠ 0 := by
    rw [add_zero, reciprocal_sample_sec_eq_sqrt, show ∀ z : ℂ, 9 + -(6*z) + z^2 = (3-z)^2 by intro; ring]
    apply pow_ne_zero 2
    exact_mod_cast (sub_pos.mpr sample_root_lt_three).ne'
  exact ((continuousAt_const.add ((continuousAt_const.mul hs).neg)).add (hs.pow 2)).eventually_ne h0

end OSR.Toolkit
