module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_03_11.StatedRules015To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralMonomialScale

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral `m` the written cofactor simplifies to `e^m` on both sides of the cut. -/
def rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAtIntegralMonomialOrder : CalculusRule := { rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewriting with
  id := "integration.rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAtIntegralMonomialOrder"
  conditions := [.int (.var "m"), .ne (.var "e") (.int 0)]
  result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
  offCutComplex := [] }

def rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAtIntegralMonomialOrder.heads : List HeadSemantics := []

theorem rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAtIntegralMonomialOrder_holds_complex :
    rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAtIntegralMonomialOrder.HoldsForAllExponentsWithHeads rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAtIntegralMonomialOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by simp [AllHeadsHaveMeaning, rubi06_03_11Rule015XPowerTimesPowerOfLinearInTanhOfBinomialRewritingAtIntegralMonomialOrder.heads], fun E _ =>
    complex_integral_monomial_scale_holds E "e" (by decide) (by decide)
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))⟩

/-- At integral `m` the written cofactor simplifies to `e^m` on both sides of the cut. -/
def rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAtIntegralMonomialOrder : CalculusRule := { rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting with
  id := "integration.rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAtIntegralMonomialOrder"
  conditions := [.int (.var "m"), .ne (.var "e") (.int 0)]
  result := .app2 .mul (.pow (.var "e") (.var "m")) (.var "I1")
  offCutComplex := [] }

def rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAtIntegralMonomialOrder.heads : List HeadSemantics := []

theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAtIntegralMonomialOrder_holds_complex :
    rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAtIntegralMonomialOrder.HoldsForAllExponentsWithHeads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAtIntegralMonomialOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by simp [AllHeadsHaveMeaning, rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingAtIntegralMonomialOrder.heads], fun E _ =>
    complex_integral_monomial_scale_holds E "e" (by decide) (by decide)
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))⟩

end OSR.Rubi
