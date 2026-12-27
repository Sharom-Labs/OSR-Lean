module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules001To014InClosedForm
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules031To052BySubstitution -- shake: keep

import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.7.8: logarithmic phases off the complex logarithm cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The printed formula where `c x^n` is off the nonpositive real ray. -/
def rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm with
    id := "integration.rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts"
    offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))] }

def rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 0`, `b = c = d = e = m = n = x = 1`. -/
theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts_holds_complex : rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals
      (rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) fun _ h => h

/-- The printed formula where `c x^n` is off the nonpositive real ray. -/
def rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm with
    id := "integration.rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts"
    offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))] }

def rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 0`, `b = c = d = e = m = n = x = 1`. -/
theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts_holds_complex : rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals
      (rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) fun _ h => h

private theorem rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction.conditions rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction.body
      rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction.result rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction, Toolkit.productExpression, Toolkit.sineExpression, Toolkit.cosineExpression,
    axTimesLogarithmOfBx, Toolkit.logarithmExpression, variableExpression, Toolkit.variableX, Toolkit.sumExpression,
    reciprocalExpression, negativeExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or, ite_false, ite_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hx : b * x ≠ 0 := lc.ln_ne _ hF.1
  refine ⟨hF.1, ⟨⟨hF.1, hc.1⟩, fun _ => FunctionHasDerivativeAt.ln lc hF.1 rfl⟩, ?_⟩
  have ha : a ≠ 0 := hc.1
  have hb : b ≠ 0 := hc.2
  have hx0 : x ≠ 0 := right_ne_zero_of_mul hx

  generalize I.ln (b * x) = u
  generalize I.sin (a * x * u) = v
  field_simp [ha, hb, hx0]
  ring

/-- Instance: `a = b = x = 1`. -/
theorem rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction_holds_real : rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction.HoldsForAllExponents .real :=
  rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction_holds_of_laws InterpretationLaws.real .real

/-- The printed formula where `b x` is off the nonpositive real ray. -/
def rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction with
    id := "integration.rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts"
    offCutComplex := [.app2 .mul (.var "b") (.var "x")] }

def rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = x = 1`. -/
theorem rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts_holds_complex : rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi04_07_08Rule049SinOfProductOfXAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

private theorem rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction.conditions rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction.body
      rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction.result rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction, Toolkit.productExpression, Toolkit.sineExpression, Toolkit.cosineExpression,
    axTimesLogarithmOfBx, Toolkit.logarithmExpression, variableExpression, Toolkit.variableX, Toolkit.sumExpression,
    reciprocalExpression, negativeExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or, ite_false, ite_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  have hx : b * x ≠ 0 := lc.ln_ne _ hF.1
  refine ⟨hF.1, ⟨⟨hF.1, hc.1⟩, fun _ => FunctionHasDerivativeAt.ln lc hF.1 rfl⟩, ?_⟩
  have ha : a ≠ 0 := hc.1
  have hb : b ≠ 0 := hc.2
  have hx0 : x ≠ 0 := right_ne_zero_of_mul hx

  generalize I.ln (b * x) = u
  generalize I.cos (a * x * u) = v
  field_simp [ha, hb, hx0]
  ring

/-- Instance: `a = b = x = 1`. -/
theorem rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction_holds_real : rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction.HoldsForAllExponents .real :=
  rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction_holds_of_laws InterpretationLaws.real .real

/-- The printed formula where `b x` is off the nonpositive real ray. -/
def rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction with
    id := "integration.rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts"
    offCutComplex := [.app2 .mul (.var "b") (.var "x")] }

def rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = x = 1`. -/
theorem rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts_holds_complex : rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi04_07_08Rule050CosOfProductOfXAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
