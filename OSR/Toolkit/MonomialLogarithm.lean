module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.PowerWeight

@[expose] public section

/-! # The laws of `LogarithmicWeightSubstitution.power` with an open part, over ℝ and over ℂ off the cut of the logarithm -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

theorem _root_.OSR.FractionalPower.LogarithmPower.realWithHeads (E : HeadInterpretation ℝ) :
    LogarithmPower (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) :=
  ⟨LogarithmPower.real.defined, LogarithmPower.real.exp_ln⟩

theorem _root_.OSR.FractionalPower.LogarithmPower.complex_away_from_log_cut (E : HeadInterpretation ℂ) :
    LogarithmPower (complexAwayFromLogCut E) (powerAwayFromLogCut E) :=
  ⟨fun _ _ h => .inl h, fun u q h =>
    (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h) q).trans (by rw [mul_comm]; rfl)⟩

end OSR.Toolkit
