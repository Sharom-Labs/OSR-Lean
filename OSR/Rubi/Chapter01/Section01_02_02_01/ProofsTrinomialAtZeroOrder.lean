module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules004To005OfFunctionAndBinomialPowerByRewriting
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ZeroOrderFactor

@[expose] public section

/-! Remove a defined zero-order factor from the residual without changing the integrand. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder : CalculusRule := { rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected with
  id := "integration.rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:5"
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  offCutComplex := []
  conditions := [.eq (.var "p") (.int 0)] }

def rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder.heads : List HeadSemantics := []

theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder_holds_real :
    rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order _ _

theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder_holds_complex :
    rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order _ _

end OSR.Rubi
