module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules009To014
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRules009To014OfSqrtOfQuadraticBinomialInSinInClosedForm -- shake: keep (the export discovers the existing complex proof here)
import OSR.Toolkit.RealEllipticPathWitness

@[expose] public section

/-! # Real sine primitives outside the printed elliptic path -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Heads OSR.Toolkit Filter Topology

/-- The source has real values near the witness, but the elliptic path from zero crosses a negative radicand. -/
theorem rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm_not_holds_real :
    ¬ rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticF_allHeadsHaveMeaning_real
  have H := EllipticFHeadHasItsMeaning.real hE
  have hr := h.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.conditions rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.body rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm.result at hr
  have hr' := (hr ellipticPathSample ?_ 0 ?_).1.self_of_nhds
  · have hp := not_realEllipticDomain_pi (m := 2) (by norm_num)
    have hdom : ¬ RealEllipticDomain Real.pi (2) := by
      exact hp
    apply hdom
    real_defined [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm, H.dom, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_neg_one,
      Function.update, DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff] at hr'
    exact (H.dom _ _).1 hr'

  · real_defined [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm, ellipticPathSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two]
  · filter_upwards [eventually_pos_quadratic_sine] with v hv
    real_defined [rubi04_01_07Rule014OneOverSqrtOfQuadraticBinomialInSinClosedForm, ellipticPathSample, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_two, intValue?_eq_some_iff, hv.le,
      (Real.sqrt_pos.2 hv).ne']
    constructor
    · linarith
    · right; left; linarith

end OSR.Rubi
