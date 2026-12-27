module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReduction
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule019OfXPowerAndQuadraticBinomialPowerAndLinearInLogOfXPowerByReduction
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRules015To017OfXPowerAndLinearPowerAndPowerOfLinearInLogOfXPowerByReduction
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRules030To032OfPowerOfLinearInLogOfXPower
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

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.conditions
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.body rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.result
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.integrals := fun env h =>
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws I P K lc oc ord env (by
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.heads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.heads], fun E _ =>
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.heads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.conditions
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.body rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.result
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.integrals := fun env h =>
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate_holds_of_laws I P K lc oc ord env (by
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.heads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.heads], fun E _ =>
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.heads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy.integrals := fun env h =>
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws I P K lc env (by
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy.heads rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy.heads], fun E _ =>
    rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy.heads rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3.integrals := fun env h =>
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_of_laws I P K lc env (by
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3.heads rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3.heads], fun E _ =>
    rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3.heads rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.conditions
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals := fun env h =>
  rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws I P K lc oc ord env (by
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.heads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.heads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.conditions
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.body rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.result
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.integrals := fun env h =>
  rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate_holds_of_laws I P K lc oc ord env (by
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.heads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.heads], fun E _ =>
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.heads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.conditions
      rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.body rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.result
      rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.integrals := fun env h =>
  rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws I P K lc oc ord env (by
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction.conditions
      rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction.body rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction.result
      rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction.integrals := fun env h =>
  rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws I P K lc oc ord env (by
    simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

end OSR.Rubi
