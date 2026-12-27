module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules013To014
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter06.Section06_05_11.ProofsRules013To014OfXPowerByRewriting

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers : CalculusRule := { rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting with
  id := "integration.rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting.heads

theorem rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers_holds_complex :
    rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers "e" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers, rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting]
  · scaled_x_defined [rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewritingIntegralXPowers, rubi06_05_11Rule014XPowerTimesPowerOfLinearInCschOfBinomialRewriting]

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers : CalculusRule := { rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting with
  id := "integration.rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting.heads

theorem rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers_holds_complex :
    rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers "e" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers, rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting]
  · scaled_x_defined [rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewritingIntegralXPowers, rubi06_05_11Rule013XPowerTimesPowerOfLinearInSechOfBinomialRewriting]

end OSR.Rubi
