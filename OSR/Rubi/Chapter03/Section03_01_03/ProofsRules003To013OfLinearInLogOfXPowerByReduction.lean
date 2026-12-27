module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRule003BinomialPowerTimesLinearInLogOfXPowerReduction
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRule010LinearPowerTimesPowerOfLinearInLogOfXPowerReduction
import OSR.Rubi.Chapter03.Section03_01_03.ProofsRules013To021WithPowersOfLinearInLogOfX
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

theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction.conditions
      rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction.body rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction.result
      rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction.integrals := fun env h =>
  rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws I P K lc env (by
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction.heads rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction.heads rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.conditions
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals := fun env h =>
  rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws I P K lc ord env (by
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.heads rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.heads rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
        (LogDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.conditions
      rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.body rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.result
      rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.integrals := fun env h =>
  rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws I P K lc oc ord env (by
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads], fun E _ =>
    rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_03Rule010LinearPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

end OSR.Rubi
