module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules039To040OfXPowerAndTwoPowersOfLinearInLogOfXPower
import OSR.Rubi.Chapter03.Section03_01_05.ProofsRules044To047OfLogOfBinomialPowerAndPowerOfLinearInLogOfXPower
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction.conditions
      rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction.body rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction.result
      rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction.integrals := fun env h =>
  rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws I P K lc oc env (by
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction.heads rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction.heads rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.conditions
      rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.body rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.result
      rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.integrals := fun env h =>
  rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate_holds_of_laws I P K lc oc env (by
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.heads rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.heads], fun E _ =>
    rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.heads rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_05Rule047LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerOverXReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
