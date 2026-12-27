module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_11.StatedOffCutFactor
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03_11.ProofsOffCutFactor

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers : CalculusRule := { rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCuts with
  id := "integration.rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCuts.conditions
  offCutComplex := [] }

noncomputable def rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCuts.heads

theorem rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers_holds_complex :
    rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers "e" (some (↑Real.pi / 2)) := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers, rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCuts]
  · scaled_x_defined [rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingIntegralXPowers, rubi04_03_11Rule020XPowerTimesPowerOfLinearInCotOfBinomialRewritingAwayFromBranchCuts]

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers : CalculusRule := { rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCuts with
  id := "integration.rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCuts.conditions
  offCutComplex := [] }

noncomputable def rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCuts.heads

theorem rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers_holds_complex :
    rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers "e" (some 0) := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers, rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCuts]
  · scaled_x_defined [rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingIntegralXPowers, rubi04_03_11Rule019XPowerTimesPowerOfLinearInTanOfBinomialRewritingAwayFromBranchCuts]

end OSR.Rubi
