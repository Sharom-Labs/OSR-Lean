module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_05.ProofsRule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction
import OSR.Rubi.Chapter03.Section03_05.ProofsRule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction
import OSR.Rubi.Chapter03.Section03_05.ProofsRules003To023ByReduction
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.conditions
      rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.body rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.result
      rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.integrals := fun env h =>
  rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate_holds_of_laws I P K lc env (by
    simp [rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads], fun E _ =>
    rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_05Rule023PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.conditions
      rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.body rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.result
      rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.integrals := fun env h =>
  rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate_holds_of_laws I P K lc env (by
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads], fun E _ =>
    rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_05Rule028SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction.conditions
      rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction.body rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction.result
      rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction.integrals := fun env h =>
  rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate_holds_of_laws I P K lc env (by
    simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction.heads rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction.heads], fun E _ =>
    rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction.heads rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_05Rule030LinearInLogOfXPowerOverSquareOfSumOfXAndLogOfXPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
