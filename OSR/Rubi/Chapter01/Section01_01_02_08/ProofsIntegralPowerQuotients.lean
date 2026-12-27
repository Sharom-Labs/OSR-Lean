module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedConstantFactor
public import OSR.Toolkit.IntegralScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsConstantFactor
import OSR.Toolkit.IntegralPowerQuotient
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section
noncomputable section

/-! # Integral powers of scaled bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral order this scaled power does not need a branch cut. -/
def rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralScaleOrder : CalculusRule :=
  { rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralScaleOrder"
    conditions := .int (.var "m") :: rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralScaleOrder.heads : List HeadSemantics :=
  rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralScaleOrder_holds_complex :
    rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralScaleOrder.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralScaleOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_power_quotient (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") []
    (by decide) (by decide) (by decide)
    (powerOfProductSplits_mul_var (by decide))

theorem rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralScaleOrder_instance :
    IntegralScaleInstance rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralScaleOrder rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex.head! "" (-2) := by
  apply integral_scale_instance_of_defined (by analytic_power_expression)
  all_goals integral_scale_values [rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralScaleOrder, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨⟨3, by norm_num⟩, ⟨2, by norm_num⟩⟩

end OSR.Rubi
