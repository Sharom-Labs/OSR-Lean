module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules013To033WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules034To052WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules053To068WithPowersOfXAndQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules069To079WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules080To090OfXPower
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRule111XTimesQuadraticBinomialPowerTimesLinearInArctanReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules005To025
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules030To032WithPowersOfLinearInArccotAndQuadraticBinomial
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules033To035WithPowersOfQuadraticBinomialByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules036To037WithPowersOfQuadraticBinomialByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules065To067WithPowersOfXAndQuadraticBinomial
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules069To070OfXAndQuadraticBinomialSquaredByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules071To072OfXSquaredAndQuadraticBinomialPowerByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules075To076OfXPowerAndQuadraticBinomialPowerByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules080To081OfXPowerAndQuadraticBinomialPowerByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules112To115OfX
import OSR.Toolkit.BranchCutShapes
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

theorem rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm.conditions
      rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm.body rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm.result := fun env h =>
  rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedFormNondegenerate_holds_of_laws I P K atc env (by
    simp [rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm.heads rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm.heads], fun E _ =>
    rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm.heads rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule021PowerOfLinearInArctanOverQuadraticBinomialClosedForm_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm.conditions
      rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm.body rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm.result := fun env h =>
  rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedFormNondegenerate_holds_of_laws I P K atc env (by
    simp [rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm.heads rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm.heads], fun E _ =>
    rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm.heads rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule022PowerOfLinearInArccotOverQuadraticBinomialClosedForm_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.conditions
      rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.body rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.result
      rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.integrals := fun env h =>
  rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_of_laws I P K atc env (by
    simp [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule111XTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy.conditions
      rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy.body rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy.result
      rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy.integrals := fun env h =>
  rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyNondegenerate_holds_of_laws I P K atc oc env (by
    simp [rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy.heads rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy.heads rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule029PowerOfLinearInArctanOverQuadraticBinomialSquaredReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)
        (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.conditions
      rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.body rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.result
      rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.integrals := fun env h =>
  rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws I P K atc oc env (by
    simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads], fun E _ =>
    rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.conditions
      rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.body rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.result
      rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.integrals := fun env h =>
  rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws I P K atc oc env (by
    simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads], fun E _ =>
    rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.conditions
      rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.body rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.result
      rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.integrals := fun env h =>
  rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws I P K atc oc env (by
    simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads], fun E _ =>
    rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.conditions
      rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.body rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.result
      rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.integrals := fun env h =>
  rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_of_laws I P K atc oc ord env (by
    simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.conditions
      rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.body rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.result
      rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.integrals := fun env h =>
  rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate_holds_of_laws I P K atc oc ord env (by
    simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.conditions
      rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.body rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.result
      rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.integrals := fun env h =>
  rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_of_laws I P K atc oc ord env (by
    simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction.conditions
      rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction.body rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction.result
      rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction.integrals := fun env h =>
  rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate_holds_of_laws I P K atc env (by
    simp [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.conditions
      rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.body rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.result
      rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.integrals := fun env h =>
  rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionNondegenerate_holds_of_laws I P K atc oc ord env (by
    simp [rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads], fun E _ =>
    rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction.conditions
      rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction.body rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction.result
      rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction.integrals := fun env h =>
  rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_of_laws I P K atc ord env (by
    simp [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction.heads rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction.heads], fun E _ =>
    rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction.heads rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
        (ArctanDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.conditions
      rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.body rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.result
      rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.integrals := fun env h =>
  rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws I P K atc ord env (by
    simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
        (ArctanDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.conditions
      rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.body rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.result
      rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.integrals := fun env h =>
  rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws I P K atc oc env (by
    simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)
        (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.conditions
      rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.body rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.result
      rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.integrals := fun env h =>
  rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_of_laws I P K atc oc env (by
    simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.conditions
      rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.body rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.result
      rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.integrals := fun env h =>
  rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws I P K atc ord env (by
    simp [rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads], fun E _ =>
    rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
        (ArctanDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.conditions
      rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.body rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.result
      rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.integrals := fun env h =>
  rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_of_laws I P K atc ord env (by
    simp [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
        (ArctanDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction.conditions
      rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction.body rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction.result
      rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction.integrals := fun env h =>
  rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_of_laws I P K atc ord env (by
    simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction.heads rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction.heads], fun E _ =>
    rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction.heads rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
        (ArctanDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.conditions
      rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.body rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.result
      rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.integrals := fun env h =>
  rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws I P K atc ord env (by
    simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow
        (ArctanDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.conditions
      rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.body rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.result
      rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.integrals := fun env h =>
  rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws I P K atc oc env (by
    simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)
        (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.conditions
      rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.body rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.result
      rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.integrals := fun env h =>
  rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_of_laws I P K atc oc env (by
    simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

theorem rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction.conditions
      rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction.body rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction.result
      rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction.integrals := fun env h =>
  rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_of_laws I P K atc oc env (by
    simp [rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at h
    simp [rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one]
    implied_conditions N)

theorem rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction.heads rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction.heads], fun E _ =>
    rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      (.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction.heads rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E) (.complex_away_from_log_cut E)

end OSR.Rubi
