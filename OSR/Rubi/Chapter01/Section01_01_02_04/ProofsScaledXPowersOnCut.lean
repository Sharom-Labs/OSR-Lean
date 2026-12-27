module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRule013
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules013To067ByRewriting

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_, _] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers "e" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers, rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting]
  · scaled_x_defined [rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPowers, rubi01_01_02_04Rule013TwoXPowersTimesQuadraticBinomialPowerRewriting]

end OSR.Rubi
