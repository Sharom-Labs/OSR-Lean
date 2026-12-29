module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules013To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralMonomialScale

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral `m` the written cofactor simplifies to `d^m` on both sides of the cut. -/
def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAtIntegralMonomialOrder : CalculusRule := { rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting with
  id := "integration.rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAtIntegralMonomialOrder"
  conditions := [.int (.var "m"), .ne (.var "d") (.int 0)]
  result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
  offCutComplex := [] }

def rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAtIntegralMonomialOrder.heads : List HeadSemantics := []

theorem rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAtIntegralMonomialOrder_holds_complex :
    rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAtIntegralMonomialOrder.HoldsForAllExponentsWithHeads rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAtIntegralMonomialOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule021XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingAtIntegralMonomialOrder.heads], fun E _ =>
    complex_integral_monomial_scale_holds E "d" (by decide) (by decide)
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))⟩

/-- At integral `m` the written cofactor simplifies to `d^m` on both sides of the cut. -/
def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAtIntegralMonomialOrder : CalculusRule := { rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting with
  id := "integration.rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAtIntegralMonomialOrder"
  conditions := [.int (.var "m"), .ne (.var "d") (.int 0)]
  result := .app2 .mul (.pow (.var "d") (.var "m")) (.var "I1")
  offCutComplex := [] }

def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAtIntegralMonomialOrder.heads : List HeadSemantics := []

theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAtIntegralMonomialOrder_holds_complex :
    rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAtIntegralMonomialOrder.HoldsForAllExponentsWithHeads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAtIntegralMonomialOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingAtIntegralMonomialOrder.heads], fun E _ =>
    complex_integral_monomial_scale_holds E "d" (by decide) (by decide)
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))⟩

end OSR.Rubi
