module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ZeroOrderFactor

@[expose] public section

/-! Remove a defined zero-order factor from the residual without changing the integrand. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder : CalculusRule := { rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:5"
  conditions := [.eq (.var "p") (.int 0)]
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q"))))]
  offCutComplex := [] }

def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder_holds_real :
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order _ _

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder_holds_complex :
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order _ _

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder : CalculusRule := { rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:6"
  conditions := [.eq (.var "p") (.int 0)]
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q"))))]
  offCutComplex := [] }

def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder_holds_real :
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order _ _

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder_holds_complex :
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order _ _

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder : CalculusRule := { rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:92"
  conditions := [.eq (.var "p") (.int 0)]
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  offCutComplex := [] }

def rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder_holds_real :
    rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order _ _

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder_holds_complex :
    rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order _ _

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder : CalculusRule := { rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:102"
  conditions := [.eq (.var "p") (.int 0)]
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  offCutComplex := [] }

def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder_holds_real :
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order _ _

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder_holds_complex :
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order _ _

/-- At zero order discard the defined zeroth power in the residual, leaving the original source unchanged. -/
def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder : CalculusRule := { rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:80"
  conditions := [.eq (.var "p") (.int 0)]
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  offCutComplex := [] }

def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder_holds_real :
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder.heads .real := by
  refine ⟨by simp [rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.realWithHeads E).reduction_holds_of_zero_order _ _

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder_holds_complex :
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtZeroOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact (InterpretationLaws.complexWithHeads E).reduction_holds_of_zero_order _ _

end OSR.Rubi
