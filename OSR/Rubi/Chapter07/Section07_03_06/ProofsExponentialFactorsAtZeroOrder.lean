module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules021To081
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ZeroOrderFactor

@[expose] public section

/-! Remove a defined zero-order factor from the residual without changing the integrand. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder : CalculusRule := { rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:21"
  result := .var "I1"
  integrals := [("I1", (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x"))))))]
  offCutComplex := []
  conditions := [.eq (.var "p") (.int 0)] }

def rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder_holds_real :
    rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order_left _ _

theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder_holds_complex :
    rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order_left _ _

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder : CalculusRule := { rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:31"
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []
  conditions := [.eq (.var "p") (.int 0)] }

def rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder_holds_real :
    rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order_middle _ _ _

theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder_holds_complex :
    rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order_middle _ _ _

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder : CalculusRule := { rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:33"
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []
  conditions := [.eq (.var "p") (.int 0)] }

def rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder_holds_real :
    rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order_middle _ _ _

theorem rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder_holds_complex :
    rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order_middle _ _ _

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder : CalculusRule := { rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting with
  id := "integration.rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:34"
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []
  conditions := [.eq (.var "p") (.int 0)] }

def rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder_holds_real :
    rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order_middle _ _ _

theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder_holds_complex :
    rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order_middle _ _ _

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder : CalculusRule := { rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewriting with
  id := "integration.rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:75"
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  offCutComplex := []
  conditions := [.eq (.var "p") (.int 0)] }

def rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder_holds_real :
    rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order_middle _ _ _

theorem rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder_holds_complex :
    rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi07_03_06Rule081FunctionTimesBinomialPowerTimesExpOfArccothRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order_middle _ _ _

end OSR.Rubi
