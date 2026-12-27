module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_03_11.StatedRules015To016
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter06.Section06_03_11.ProofsRules015To016OfXPowerByRewriting

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers : CalculusRule := { rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting with
  id := "integration.rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting.heads

theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers_holds_complex :
    rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers "e" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers, rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting]
  · scaled_x_defined [rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewritingIntegralXPowers, rubi06_03_11Rule016XPowerTimesPowerOfLinearInCothOfBinomialRewriting]

end OSR.Rubi
