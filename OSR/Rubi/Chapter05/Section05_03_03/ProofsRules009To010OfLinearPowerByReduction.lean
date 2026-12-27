module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules001To022
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_03.ProofsRules009To022OfLinearPowerByReduction
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Reduction formulas over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ

Each follows from the variant that asks for nonzero denominators, because the conditions of
the rule imply it.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy.conditions
      rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy.body rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy.result
      rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy.integrals := fun env h =>
  rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_of_laws I P K atc env (by
    simp [rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy.heads rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy.heads], fun E _ =>
    rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy.heads rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_03Rule009LinearPowerTimesLinearInArctanReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction.conditions
      rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction.body rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction.result
      rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction.integrals := fun env h =>
  rubi05_03_03Rule010LinearPowerTimesLinearInArccotReductionNondegenerate_holds_of_laws I P K atc env (by
    simp [rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi05_03_03Rule010LinearPowerTimesLinearInArccotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction.heads rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction.heads rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_03Rule010LinearPowerTimesLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
