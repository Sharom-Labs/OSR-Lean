module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedConstantFactor
public import OSR.Toolkit.IntegralScaleInstances
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Rubi.Chapter02.Section02_03.ProofsConstantFactor
import OSR.Toolkit.IntegralPowerQuotient

@[expose] public section
noncomputable section

/-! # Integral powers of scaled bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral order this scaled power does not need a branch cut. -/
def rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder : CalculusRule :=
  { rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting with
    id := "integration.rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder"
    conditions := .int (.var "m") :: rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder.heads : List HeadSemantics :=
  rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.heads

theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder_holds_complex :
    rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder.HoldsForAllExponentsWithHeads rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <| by
  obtain ⟨hs, -⟩ := rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_power_quotient (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1))))
      (.var "m") []
    (by decide) (by decide) (by decide)
    (fun env hc => rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting_integrand_splits L env hc.2)


theorem rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder_instance :
    IntegralScaleInstance rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting.offCutComplex.head! "" (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_scale_values [rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting]
  · have hz : ∀ᶠ t : ℂ in 𝓝 (-2), 1 + t ≠ 0 :=
      (show Continuous fun t : ℂ => 1 + t by fun_prop).continuousAt.eventually_ne (by norm_num)
    filter_upwards [hz] with t hz
    integral_scale_values [rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting]
    exact ⟨.inr ⟨hz, 3, by norm_num⟩, .inr ⟨hz, 2, by norm_num⟩⟩
  · integral_scale_values [rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewritingIntegralScaleOrder, rubi02_03Rule023LinearPowerTimesExpOfBinomialInLinearRewriting]

end OSR.Rubi
