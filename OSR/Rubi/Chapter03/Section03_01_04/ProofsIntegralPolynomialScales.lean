module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
public import OSR.Toolkit.IntegralScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_04.ProofsRule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting
import OSR.Toolkit.IntegralScaledFactor

@[expose] public section
noncomputable section

/-! # Integral powers of scaled polynomial and generalized polynomial bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral order this scaled power does not need a branch cut. -/
def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder : CalculusRule :=
  { rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder"
    conditions := .int (.var "q") :: rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder.heads : List HeadSemantics :=
  rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.heads

theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder_holds_complex :
    rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder.HoldsForAllExponentsWithHeads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_split_powers (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2))))
      (.var "d")
      (.var "q") "k" []
    (by decide) (by decide) (by decide) (by decide)
    (fun env hc => rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting_integrand_splits L env hc.2)


theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder_instance :
    IntegralScaleInstance rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting.offCutComplex.head! "logPolynomial" 2 := by
  refine ⟨?_, ?_, ?_⟩
  · integral_scale_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting]
  · have hz : ∀ᶠ t : ℂ in 𝓝 2, -1 + t ^ 2 ≠ 0 :=
      (show Continuous fun t : ℂ => -1 + t ^ 2 by fun_prop).continuousAt.eventually_ne (by norm_num)
    filter_upwards [isOpen_ne.mem_nhds (show (2 : ℂ) ≠ 0 by norm_num), hz] with t h0 hz
    integral_scale_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting]
    exact ⟨⟨.inr ⟨h0, 3, by norm_num⟩, .inr ⟨hz, 3, by norm_num⟩⟩, .inr ⟨h0, 2, by norm_num⟩, h0⟩
  · integral_scale_values [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingIntegralPolynomialOrder, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting]

end OSR.Rubi
