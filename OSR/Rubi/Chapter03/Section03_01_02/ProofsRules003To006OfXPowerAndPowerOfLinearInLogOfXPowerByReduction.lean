module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_01_02.ProofsRule005XPowerTimesPowerOfLinearInLogOfXPowerReduction
import OSR.Rubi.Chapter03.Section03_01_02.ProofsRule006XPowerTimesPowerOfLinearInLogOfXPowerReduction
import OSR.Rubi.Chapter03.Section03_01_02.ProofsRules003To004OfXPowerAndLinearInLogOfXPowerInClosedForm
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

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.conditions
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.body rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.result
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.integrals := fun env h =>
  rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws I P K lc oc env (by
    simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads], fun E _ =>
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)
        (.complex_away_from_log_cut E)

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.conditions
      rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.body rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.result
      rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.integrals := fun env h =>
  rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws I P K lc ord env (by
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads], fun E _ =>
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
        (LogDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm.conditions
      rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm.body rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm.result := fun env h =>
  rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate_holds_of_laws I P K lc env (by
    simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    simp [rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    implied_conditions N)

theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm.heads rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm.heads], fun E _ =>
    rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm.heads rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_02Rule003XPowerTimesLinearInLogOfXPowerClosedForm_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
