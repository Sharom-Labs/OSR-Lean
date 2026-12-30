module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules008To032
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules008To032OfSqrtOfLinearInSinInClosedForm -- shake: keep (the export discovers the existing complex proof here)
import OSR.Toolkit.RealEllipticPathWitness

@[expose] public section

/-! # Real sine primitives outside the printed elliptic path -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Heads OSR.Toolkit Filter Topology

/-- The source has real values near the witness, but the elliptic path from zero crosses a negative radicand. -/
theorem rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm_not_holds_real :
    ¬ rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticE_allHeadsHaveMeaning_real
  have H := EllipticEHeadHasItsMeaning.real hE
  have hr := h.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.conditions rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.body rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm.result at hr
  have hr' := (hr ellipticPathSample ?_ 0 ?_).1.self_of_nhds
  · have hp := not_realEllipticDomain_pi (m := 4 / 3) (by norm_num)
    have hdom : ¬ RealEllipticEDomain Real.pi (4 / 3) := by
      simpa [RealEllipticEDomain, show ¬ (4 / 3 : ℝ) ≤ 1 by norm_num] using hp
    apply hdom
    real_defined [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm, H.dom, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_neg_one,
      Function.update, DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff] at hr'
    apply (H.dom _ _).1
    rwa [show (1 / 2 : ℝ) * (Real.pi + Real.pi / 2 + Real.pi * (1 / 2)) = Real.pi by ring] at hr'

  · real_defined [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two]
  · filter_upwards [eventually_pos_linear_sine] with v hv
    real_defined [rubi04_01_01_01Rule024SqrtOfLinearInSinClosedForm, ellipticPathSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two, intValue?_eq_some_iff, hv.le,
      (Real.sqrt_pos.2 hv).ne']
    linarith

/-- The source has real values near the witness, but the elliptic path from zero crosses a negative radicand. -/
theorem rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm_not_holds_real :
    ¬ rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticF_allHeadsHaveMeaning_real
  have H := EllipticFHeadHasItsMeaning.real hE
  have hr := h.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.conditions rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.body rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm.result at hr
  have hr' := (hr ellipticPathSample ?_ 0 ?_).1.self_of_nhds
  · have hp := not_realEllipticDomain_pi (m := 4 / 3) (by norm_num)
    have hdom : ¬ RealEllipticDomain Real.pi (4 / 3) := by
      exact hp
    apply hdom
    real_defined [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm, H.dom, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_neg_one,
      Function.update, DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff] at hr'
    apply (H.dom _ _).1
    rwa [show (1 / 2 : ℝ) * (Real.pi + Real.pi / 2 + Real.pi * (1 / 2)) = Real.pi by ring] at hr'

  · real_defined [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two]
  · filter_upwards [eventually_pos_linear_sine] with v hv
    real_defined [rubi04_01_01_01Rule032OneOverSqrtOfLinearInSinClosedForm, ellipticPathSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two, intValue?_eq_some_iff, hv.le,
      (Real.sqrt_pos.2 hv).ne']
    constructor
    · linarith
    · right; left; linarith

end OSR.Rubi
