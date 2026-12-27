module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To012WithPowersOfLinearInArccotOrArctan
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules013To033WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules034To052WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules053To068WithPowersOfXAndQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules069To079WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules080To090OfXPower
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules093To104WithPowersOfLinearInArccotOrArctan
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules005To025
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules030To032WithPowersOfLinearInArccotAndQuadraticBinomial
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules033To035WithPowersOfQuadraticBinomialByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules033To104WithPowersOfLinearInCoshOrArccotOrArctan
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules036To037WithPowersOfQuadraticBinomialByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules038To040OfQuadraticBinomialPowerByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules041To052WithPowersOfQuadraticBinomial
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules065To067WithPowersOfXAndQuadraticBinomial
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules071To072OfXSquaredAndQuadraticBinomialPowerByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules075To076OfXPowerAndQuadraticBinomialPowerByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules078To079OfXPowerAndQuadraticBinomialPowerByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules083To087OfXPower
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules088To089OfXPower
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules090To098WithPowersOfXAndQuadraticBinomialByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules099To100OfXPowerAndSqrtQuadraticBinomialByReduction
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules101To102OfXPowerAndQuadraticBinomialPowerByExpansion
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules120To122WithPowersOfQuadraticBinomial
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.OffLogLaws

@[expose] public section

/-!
# Rubi section 5.3.4: rules over ℝ and, off the branch cuts of their arctangents, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion.heads rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion.heads], fun E _ =>
    rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion.heads rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)
        complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting.heads rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting.heads], fun E _ =>
    rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting.heads rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting.heads rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting.heads], fun E _ =>
    rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting.heads rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccotRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (PositiveAddOneNonzeroLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule014QuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (PositiveAddOneNonzeroLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (PositiveAddOneNonzeroLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (PositiveAddOneNonzeroLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ =>
    rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (HalfIntegerPowerLaws.real_with_heads E) (InverseFunctionDerivativeLaws.real_with_heads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (HalfIntegerPowerLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)
        (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction.heads rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction.heads], fun E _ =>
    rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (HalfIntegerPowerLaws.real_with_heads E) (InverseFunctionDerivativeLaws.real_with_heads E)
      (ArctanDerivativeLaws.real_with_heads E) real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction.heads rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (HalfIntegerPowerLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)
        (ArctanDerivativeLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads], fun E _ =>
    rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads], fun E _ =>
    rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting.heads rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting.heads], fun E _ =>
    rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting.heads rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting.heads rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting.heads], fun E _ =>
    rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting.heads rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (h1 : InverseFunctionDerivativeLaws I) (h2 : ArctanDerivativeLaws I) (h3 : StrictOrderLaws I)
    (h4 : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.conditions
      rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.body rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.result
      rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.integrals := fun env h t hF => by
  have H := rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws I P K h1 h2 h3 h4 env (by
    simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at h
    have m0 := (h4.1 _ h.2.2.1).1
    simp [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two]
    tauto) t hF
  refine ⟨H.1, fun Φ hΦ => ?_⟩
  obtain ⟨d1, d2⟩ := H.2 Φ hΦ
  refine ⟨d1.mono fun v hv => ?_, d2.congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · simp only [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, DefinedWithPowers, true_and, and_assoc] at hv ⊢
    exact hv
  · simp only [rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReductionListCopyNondegenerate, evalWithPowers]
    ring

theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule089XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule097PowerOfLinearInArctanOverProductOfXSquaredAndSqrtQuadraticBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule099XPowerTimesPowerOfLinearInArctanOverSqrtQuadraticBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule090XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule098PowerOfLinearInArccotOverProductOfXSquaredAndSqrtQuadraticBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)
      (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E) real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule100XPowerTimesPowerOfLinearInArccotOverSqrtQuadraticBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)
        (StrictOrderLaws.complex_away_from_log_cut E) complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads], fun E _ =>
    rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)
      real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)
        complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads], fun E _ =>
    rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads], fun E _ =>
    rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads], fun E _ =>
    rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)
        complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads], fun E _ =>
    rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)
      real_linear_ne_zero_of_one_lt_or_lt_neg_one⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)
        complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting.heads rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting.heads], fun E _ =>
    rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting.heads rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting.heads rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting.heads], fun E _ =>
    rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting.heads rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (StrictOrderLaws.complex_away_from_log_cut E)

end OSR.Rubi
