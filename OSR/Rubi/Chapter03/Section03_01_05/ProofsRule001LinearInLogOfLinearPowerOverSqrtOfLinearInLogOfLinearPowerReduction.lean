module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules001To015OfPowersOfLinearInLog
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# Rubi section 3.1.5: rules over ℝ and, off their branch cuts, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (h1 : InverseFunctionDerivativeLaws I) (h2 : LogDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.conditions
      rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.body rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.result
      rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.integrals := fun env h =>
  rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate_holds_of_laws I P K h1 h2 env (by
    simp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.heads rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.heads rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ =>
      rubi03_01_05Rule001LinearInLogOfLinearPowerOverSqrtOfLinearInLogOfLinearPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
