module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules019To046
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Elliptic

@[expose] public section

/-! # Real elliptic formulas at a negative endpoint ratio -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Heads OSR.Toolkit Filter Topology

private noncomputable def ratioChartSample (secant : Bool) (s : String) : ℝ :=
  if s = "a" then -4 else if s = "b" ∨ s = "c" then 3
  else if s = "e" then (if secant then Real.pi / 3 else Real.pi / 6) else 1

private theorem eventually_positive_ratio_bases {g : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt g t) (hg : g t = 2) :
    ∀ᶠ v in 𝓝 t, 0 < -4 + 3 * g v ∧ 0 < 3 + g v := by
  exact ((continuousAt_const.add (continuousAt_const.mul hc)).eventually (lt_mem_nhds (by norm_num [hg]))).and
    ((continuousAt_const.add hc).eventually (lt_mem_nhds (by norm_num [hg])))

private theorem sec_pi_div_three : RealFunctions.sec (Real.pi / 3) = 2 := by
  norm_num [RealFunctions.sec, Real.cos_pi_div_three]

private theorem csc_pi_div_six : RealFunctions.csc (Real.pi / 6) = 2 := by
  norm_num [RealFunctions.csc, Real.sin_pi_div_six]

/-- The two source roots are positive, but the constant endpoint ratio is negative. -/
theorem rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm_not_holds_real :
    ¬ rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticF_allHeadsHaveMeaning_real
  have hr := h.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm.conditions rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm.body rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm.result at hr
  have hr' := (hr (ratioChartSample false) ?_ 0 ?_).1.self_of_nhds
  · real_defined [rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm, ratioChartSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_neg_one, intValue?_eq_some_iff] at hr'
  · real_defined [rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm, ratioChartSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two]
  · have hphase : ContinuousAt (fun v : ℝ => Real.sin (Real.pi / 6 + v)) 0 := by fun_prop
    have hz : Real.sin (Real.pi / 6 + 0) ≠ 0 := by norm_num [Real.sin_pi_div_six]
    have hcont : ContinuousAt (fun v : ℝ => RealFunctions.csc (Real.pi / 6 + v)) 0 :=
      continuousAt_const.div hphase hz
    have near := eventually_positive_ratio_bases hcont (by simpa using csc_pi_div_six)
    filter_upwards [hphase.eventually_ne hz, near] with v hv hpos
    have hroot : 0 < √(-4 + 3 * RealFunctions.csc (Real.pi / 6 + v)) * √(3 + RealFunctions.csc (Real.pi / 6 + v)) :=
      mul_pos (Real.sqrt_pos.2 hpos.1) (Real.sqrt_pos.2 hpos.2)
    real_defined [rubi04_05_02_02Rule035CscOverTwoSqrtsOfLinearInCscClosedForm, ratioChartSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, intValue?_eq_some_iff, hv, hpos.1, hpos.2, hpos.1.le, hpos.2.le, hpos.1.ne', hpos.2.ne', hroot.ne']

/-- The two source roots are positive, but the constant endpoint ratio is negative. -/
theorem rubi04_05_02_02Rule045FourTrigPowersClosedForm_not_holds_real :
    ¬ rubi04_05_02_02Rule045FourTrigPowersClosedForm.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule045FourTrigPowersClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticE_allHeadsHaveMeaning_real
  have hr := h.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_05_02_02Rule045FourTrigPowersClosedForm.conditions rubi04_05_02_02Rule045FourTrigPowersClosedForm.body rubi04_05_02_02Rule045FourTrigPowersClosedForm.result at hr
  have hr' := (hr (ratioChartSample true) ?_ 0 ?_).1.self_of_nhds
  · real_defined [rubi04_05_02_02Rule045FourTrigPowersClosedForm, ratioChartSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_neg_one, intValue?_eq_some_iff] at hr'
  · real_defined [rubi04_05_02_02Rule045FourTrigPowersClosedForm, ratioChartSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two]
  · have hphase : ContinuousAt (fun v : ℝ => Real.cos (Real.pi / 3 + v)) 0 := by fun_prop
    have hz : Real.cos (Real.pi / 3 + 0) ≠ 0 := by norm_num [Real.cos_pi_div_three]
    have hcont : ContinuousAt (fun v : ℝ => RealFunctions.sec (Real.pi / 3 + v)) 0 :=
      continuousAt_const.div hphase hz
    have near := eventually_positive_ratio_bases hcont (by simpa using sec_pi_div_three)
    filter_upwards [hphase.eventually_ne hz, near] with v hv hpos
    have hroot : 0 < √(-4 + 3 * RealFunctions.sec (Real.pi / 3 + v)) * √(3 + RealFunctions.sec (Real.pi / 3 + v)) :=
      mul_pos (Real.sqrt_pos.2 hpos.1) (Real.sqrt_pos.2 hpos.2)
    real_defined [rubi04_05_02_02Rule045FourTrigPowersClosedForm, ratioChartSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, intValue?_eq_some_iff, hv, hpos.1, hpos.2, hpos.1.le, hpos.2.le, hpos.1.ne', hpos.2.ne', hroot.ne']

/-- The two source roots are positive, but the constant endpoint ratio is negative. -/
theorem rubi04_05_02_02Rule046FourTrigPowersClosedForm_not_holds_real :
    ¬ rubi04_05_02_02Rule046FourTrigPowersClosedForm.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule046FourTrigPowersClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticE_allHeadsHaveMeaning_real
  have hr := h.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_05_02_02Rule046FourTrigPowersClosedForm.conditions rubi04_05_02_02Rule046FourTrigPowersClosedForm.body rubi04_05_02_02Rule046FourTrigPowersClosedForm.result at hr
  have hr' := (hr (ratioChartSample false) ?_ 0 ?_).1.self_of_nhds
  · real_defined [rubi04_05_02_02Rule046FourTrigPowersClosedForm, ratioChartSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_neg_one, intValue?_eq_some_iff] at hr'
  · real_defined [rubi04_05_02_02Rule046FourTrigPowersClosedForm, ratioChartSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two]
  · have hphase : ContinuousAt (fun v : ℝ => Real.sin (Real.pi / 6 + v)) 0 := by fun_prop
    have hz : Real.sin (Real.pi / 6 + 0) ≠ 0 := by norm_num [Real.sin_pi_div_six]
    have hcont : ContinuousAt (fun v : ℝ => RealFunctions.csc (Real.pi / 6 + v)) 0 :=
      continuousAt_const.div hphase hz
    have near := eventually_positive_ratio_bases hcont (by simpa using csc_pi_div_six)
    filter_upwards [hphase.eventually_ne hz, near] with v hv hpos
    have hroot : 0 < √(-4 + 3 * RealFunctions.csc (Real.pi / 6 + v)) * √(3 + RealFunctions.csc (Real.pi / 6 + v)) :=
      mul_pos (Real.sqrt_pos.2 hpos.1) (Real.sqrt_pos.2 hpos.2)
    real_defined [rubi04_05_02_02Rule046FourTrigPowersClosedForm, ratioChartSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, intValue?_eq_some_iff, hv, hpos.1, hpos.2, hpos.1.le, hpos.2.le, hpos.1.ne', hpos.2.ne', hroot.ne']

end OSR.Rubi
