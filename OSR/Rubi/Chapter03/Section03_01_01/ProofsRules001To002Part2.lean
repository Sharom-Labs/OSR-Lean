module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_01.StatedRules001To006
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_01.ProofsRules001To002
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.OffCutWeights

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 3.1.1 #1 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi03_01_01Rule001LogOfXPowerClosedFormAwayFromBranchCuts : CalculusRule := {rubi03_01_01Rule001LogOfXPowerClosedForm with
  id := rubi03_01_01Rule001LogOfXPowerClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi03_01_01Rule001LogOfXPowerClosedForm.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi03_01_01Rule001LogOfXPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi03_01_01Rule001LogOfXPowerClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_01Rule001LogOfXPowerClosedFormAwayFromBranchCuts.heads rubi03_01_01Rule001LogOfXPowerClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_01Rule001LogOfXPowerClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals
      (rubi03_01_01Rule001LogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) fun _ h => List.mem_append_left _ h

/-- 3.1.1 #2 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAwayFromBranchCuts : CalculusRule := {rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction with
  id := rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.id ++ "AwayFromBranchCuts"
  conditions := rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h =>
        hc c (List.mem_append_left _ h)

/-- At zero order the written logarithm is constant even on its principal cut. -/
def rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder : CalculusRule := { rubi03_01_01Rule001LogOfXPowerClosedForm with
  id := "integration.rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder"
  legacyId := some "rubi:3 Logarithms/3.1.1 (a+b log(c x^n))^p:1"
  conditions := [.eq (.var "n") (.int 0)] }

def rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder.heads : List HeadSemantics := []

theorem rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder_holds_complex :
    rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder.HoldsForAllExponentsWithHeads rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder.heads], fun E _ => ⟨by simp [rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder, rubi03_01_01Rule001LogOfXPowerClosedForm], by simp [rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder, rubi03_01_01Rule001LogOfXPowerClosedForm], ?_⟩⟩
  intro env hc t hF
  have hn := hc _ List.mem_cons_self
  simp [ConditionHoldsWithPrincipalValues, evalWithPowers] at hn
  simp [CalculusRule.HoldsOnDomain, rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder, rubi03_01_01Rule001LogOfXPowerClosedForm, logarithmOfCoefficientTimesXPower,
    Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableX, variableExpression, Toolkit.logarithmExpression,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, HasValueOffCuts, evalWithPowers, hn,
    PowerExtension.complexWithHeads, Complex.cpow_zero] at hF ⊢
  refine ⟨hF, ?_⟩
  simpa using (hasDerivAt_id' t).mul_const ((FieldInterpretation.complex.withHeadInterpretation E).ln (env "c"))

/-- At `c = -1`, the source has its principal value at `x = 1`. -/
example :
    let env : String → ℂ := fun k => if k = "n" then 0 else if k = "c" then -1 else 1
    let E : HeadInterpretation ℂ := .none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    AllConditionsHold I P env rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder.conditions ∧ TermIsDefined I P env rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder.body := by
  norm_num [rubi03_01_01Rule001LogOfXPowerClosedFormAtZeroOrder, rubi03_01_01Rule001LogOfXPowerClosedForm, logarithmOfCoefficientTimesXPower, Toolkit.productExpression, Toolkit.variableX,
    variableExpression, Toolkit.logarithmExpression, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff]

end OSR.Rubi
