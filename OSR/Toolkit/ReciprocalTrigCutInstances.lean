module

public import OSR.Interp
import OSR.Toolkit.IntegralCutPointInstances

@[expose] public section

/-! # A common witness for reciprocal trigonometric cuts -/

namespace OSR.Toolkit
open OSR Filter Topology

local notation "a" => ((Real.pi : ℂ) / 4)
local notation "r" => (Real.sqrt 2 / (2 : ℝ))

private theorem angle_cast : a = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl

theorem reciprocal_sample_sin : Complex.sin a = (r : ℂ) := by
  rw [angle_cast, ← Complex.ofReal_sin, Real.sin_pi_div_four, Complex.ofReal_div, Complex.ofReal_ofNat]

theorem reciprocal_sample_cos : Complex.cos a = (r : ℂ) := by
  rw [angle_cast, ← Complex.ofReal_cos, Real.cos_pi_div_four, Complex.ofReal_div, Complex.ofReal_ofNat]

theorem reciprocal_sample_tan : Complex.tan a = 1 := by
  rw [angle_cast, ← Complex.ofReal_tan, Real.tan_pi_div_four, Complex.ofReal_one]

theorem reciprocal_sample_sec : ComplexFunctions.sec a = ((r⁻¹ : ℝ) : ℂ) := by
  rw [ComplexFunctions.sec, one_div, reciprocal_sample_cos, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat]

theorem reciprocal_sample_csc : ComplexFunctions.csc a = ((r⁻¹ : ℝ) : ℂ) := by
  rw [ComplexFunctions.csc, one_div, reciprocal_sample_sin, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat]

private theorem reciprocal_sample_cot : Complex.cot a = 1 := by
  rw [Complex.cot, reciprocal_sample_cos, reciprocal_sample_sin, div_self]
  have h : (0 : ℝ) < r := by positivity
  exact_mod_cast h.ne'

/-- All six trig functions, and one plus each, are nonzero near the sample.
The argument is `π/4+x`, so the sample does not require a constant argument. -/
theorem reciprocal_trig_sample_near : ∀ᶠ x : ℂ in 𝓝 0,
    Complex.sin (a+x) ≠ 0 ∧ Complex.cos (a+x) ≠ 0 ∧ Complex.tan (a+x) ≠ 0 ∧
    Complex.cot (a+x) ≠ 0 ∧ ComplexFunctions.sec (a+x) ≠ 0 ∧ ComplexFunctions.csc (a+x) ≠ 0 ∧
    1 + Complex.sin (a+x) ≠ 0 ∧ 1 + Complex.tan (a+x) ≠ 0 ∧ 1 + ComplexFunctions.sec (a+x) ≠ 0 ∧
    1 + ComplexFunctions.csc (a+x) ≠ 0 ∧ 1 + Complex.cos (a+x) ≠ 0 := by
  have hr : 0 < r := by positivity
  have hs : ContinuousAt (fun x : ℂ => Complex.sin (a+x)) 0 :=
    Complex.continuous_sin.continuousAt.comp (continuousAt_id.const_add _)
  have hc : ContinuousAt (fun x : ℂ => Complex.cos (a+x)) 0 :=
    Complex.continuous_cos.continuousAt.comp (continuousAt_id.const_add _)
  have hs0 : Complex.sin (a+0) ≠ 0 := by rw [add_zero, reciprocal_sample_sin]; exact_mod_cast hr.ne'
  have hc0 : Complex.cos (a+0) ≠ 0 := by rw [add_zero, reciprocal_sample_cos]; exact_mod_cast hr.ne'
  have ht : ContinuousAt (fun x : ℂ => Complex.tan (a+x)) 0 := by
    simp only [Complex.tan_eq_sin_div_cos]
    exact hs.div hc hc0
  have hcot : ContinuousAt (fun x : ℂ => Complex.cot (a+x)) 0 := by
    simp only [Complex.cot]
    exact hc.div hs hs0
  have hsec : ContinuousAt (fun x : ℂ => ComplexFunctions.sec (a+x)) 0 := by
    simpa only [ComplexFunctions.sec, one_div] using hc.fun_inv₀ hc0
  have hcsc : ContinuousAt (fun x : ℂ => ComplexFunctions.csc (a+x)) 0 := by
    simpa only [ComplexFunctions.csc, one_div] using hs.fun_inv₀ hs0
  simp only [Filter.eventually_and]
  refine ⟨hs.eventually_ne hs0, hc.eventually_ne hc0, ht.eventually_ne ?_, hcot.eventually_ne ?_,
    hsec.eventually_ne ?_, hcsc.eventually_ne ?_, (continuousAt_const.add hs).eventually_ne ?_,
    (continuousAt_const.add ht).eventually_ne ?_, (continuousAt_const.add hsec).eventually_ne ?_,
    (continuousAt_const.add hcsc).eventually_ne ?_, (continuousAt_const.add hc).eventually_ne ?_⟩
  all_goals simp only [Pi.add_apply, add_zero, reciprocal_sample_sin, reciprocal_sample_cos, reciprocal_sample_tan,
    reciprocal_sample_cot, reciprocal_sample_sec, reciprocal_sample_csc]
  · norm_num
  · norm_num
  · exact_mod_cast (inv_pos.mpr hr).ne'
  · exact_mod_cast (inv_pos.mpr hr).ne'
  · exact_mod_cast (show 0 < 1 + r by positivity).ne'
  · norm_num
  · exact_mod_cast (show 0 < 1 + r⁻¹ by positivity).ne'
  · exact_mod_cast (show 0 < 1 + r⁻¹ by positivity).ne'
  · exact_mod_cast (show 0 < 1 + r by positivity).ne'

macro "reciprocal_trig_sample" " [" v:Lean.Parser.Tactic.simpLemma "," o:Lean.Parser.Tactic.simpLemma ","
    e:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  (refine ⟨?_, ?_, ?_⟩
   all_goals integral_cut_point_values [$v, $o]
   all_goals norm_num [$e, intValue?_eq_some_iff, -Filter.eventually_and]
   all_goals try exact ⟨1, by norm_num⟩
   · simp only [← Filter.eventually_and]
     filter_upwards [reciprocal_trig_sample_near] with x ⟨hs, hc, ht, hcot, hsec, hcsc, h1s, h1t, h1sec, h1csc, h1c⟩
     repeat' apply And.intro
     all_goals first | assumption | exact Or.inr ⟨by assumption, 1, by norm_num⟩
   · norm_num [reciprocal_sample_sin, reciprocal_sample_cos, reciprocal_sample_tan, reciprocal_sample_sec, reciprocal_sample_csc] <;> (first | positivity | exact ⟨by positivity, by simp⟩)))

end OSR.Toolkit
