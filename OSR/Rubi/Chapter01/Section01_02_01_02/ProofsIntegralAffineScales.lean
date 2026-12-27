module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
public import OSR.Toolkit.AffineScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRule043AndVersion4_16Rules052To053OfLinearPowerAndQuadraticPowerByRewriting
import OSR.Toolkit.IntegralScaledFactor

@[expose] public section
noncomputable section

/-! # Integral powers of scaled affine bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "m") :: rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.heads

theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingIntegralAffineOrder_holds_complex :
    rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting_integrand_splits L env hc.2)

/-- At integral order this scaled affine power does not need a branch cut. -/
def rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "m") :: rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics :=
  rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_holds_complex :
    rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1)))))
      (.var "d")
      (.var "m") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting_integrand_splits L env hc.2)

theorem rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingIntegralAffineOrder rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting.offCutComplex.head! "d" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewritingIntegralAffineOrder, rubi01_02_01_02Version4_16Rule052LinearPowerTimesQuadraticPowerRewriting]

theorem rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_instance :
    AffineScaleInstance rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex.head! "d" := by
  apply affine_scale_instance_of_defined (by analytic_power_expression)
  all_goals affine_scale_values [rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_02_01_02Version4_16Rule053LinearPowerTimesQuadraticBinomialPowerRewriting]

end OSR.Rubi
