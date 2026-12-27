module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_04.ProofsRules002To003ByReduction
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

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction.conditions
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction.body rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction.result
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction.integrals := fun env h =>
  rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate_holds_of_laws I P K lc oc env (by
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
