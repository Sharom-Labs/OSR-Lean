module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRule032
public import OSR.Toolkit.IntegralScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_01.ProofsRule032QuadraticBinomialPowerRewriting
import OSR.Toolkit.IntegralScaledFactor

@[expose] public section
noncomputable section

/-! # Integral powers of scaled polynomial and generalized polynomial bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral order this scaled power does not need a branch cut. -/
def rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingIntegralPolynomialOrder : CalculusRule :=
  { rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingIntegralPolynomialOrder"
    conditions := .int (.var "p") :: rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingIntegralPolynomialOrder.heads : List HeadSemantics :=
  rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingIntegralPolynomialOrder_holds_complex :
    rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingIntegralPolynomialOrder.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingIntegralPolynomialOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1)))))
      (.var "a")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting_integrand_splits L env hc.2)

theorem rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingIntegralPolynomialOrder_instance :
    IntegralScaleInstance rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingIntegralPolynomialOrder rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting.offCutComplex.head! "a" 2 := by
  apply integral_scale_instance_of_defined (by analytic_power_expression)
  all_goals integral_scale_values [rubi01_01_02_01Rule032QuadraticBinomialPowerRewritingIntegralPolynomialOrder, rubi01_01_02_01Rule032QuadraticBinomialPowerRewriting]

end OSR.Rubi
