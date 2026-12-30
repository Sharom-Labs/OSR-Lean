module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAbsoluteQuadraticFactors
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Combine the shared real powers without discarding the sign of the original integrand. -/
def rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors : CalculusRule := { rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewriting.body (quadraticAbsoluteResidual false)) (.var "I1")
  integrals := [("I1", quadraticAbsoluteResidual false)]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0)] }

def rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors.heads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingAbsoluteFactors .real := .of_off_all_cuts_real <|
  absoluteReduction_holds rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewriting false false rfl rfl rfl rfl rfl

end OSR.Rubi
