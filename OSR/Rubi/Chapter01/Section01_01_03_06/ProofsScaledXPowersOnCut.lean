module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsRules003To036OfThreeBinomialPowersAndXPowerByRewriting

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers : CalculusRule := { rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting with
  id := "integration.rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "g" rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.heads

theorem rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers_holds_complex :
    rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "g" "k" (by decide) (by decide) [_, _, _] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl | rfl) <;> analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers "g" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting]
  · scaled_x_defined [rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingIntegralXPowers, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting]

end OSR.Rubi
