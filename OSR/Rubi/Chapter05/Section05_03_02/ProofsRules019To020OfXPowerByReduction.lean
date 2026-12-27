module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_02.ProofsRule019XPowerTimesLinearInArctanOfXPowerReduction
import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules020To024OfXPower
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

theorem rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy.conditions
      rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy.body rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy.result
      rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy.integrals := fun env h =>
  rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate_holds_of_laws I P K atc al env (by
    simp [rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy.heads rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy.heads], fun E _ =>
    rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      (PowerAlgebraLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy.heads rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_02Rule019XPowerTimesLinearInArctanOfXPowerReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E)
        (.complex_away_from_log_cut E)

theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction.conditions
      rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction.body rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction.result
      rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction.integrals := fun env h =>
  rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate_holds_of_laws I P K atc al env (by
    simp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction.heads rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction.heads], fun E _ =>
    rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (PowerAlgebraLaws.real_with_heads E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction.heads rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_02Rule020XPowerTimesLinearInArccotOfXPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
