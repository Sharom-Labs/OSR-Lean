module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_03.ProofsRules010To013OfLinearPower
import OSR.Rubi.Chapter03.Section03_03.ProofsRules024To025OfXPowerAndBinomialPowerAndPowerOfLinearInLogOfLinearPower
import OSR.Rubi.Chapter03.Section03_03.ProofsRules039To043OfPowerOfLinearInLogOfLinearPower
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.NonzeroLinears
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

theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.conditions
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.body rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.result
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.integrals := fun env h =>
  rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws I P K lc oc env (by
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads], fun E _ =>
    rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)
        (.complex_away_from_log_cut E)

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.conditions
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.body rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.result
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.integrals := fun env h =>
  rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws I P K lc oc ord env (by
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads], fun E _ =>
    rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction.conditions
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction.body rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction.result
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction.integrals := fun env h =>
  rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate_holds_of_laws I P K lc oc env (by
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction.heads rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction.heads], fun E _ =>
    rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction.heads rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
