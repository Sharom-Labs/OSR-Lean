module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedOffCutFactor
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_12.ProofsOffCutFactor

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers : CalculusRule := { rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts with
  id := "integration.rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions
  offCutComplex := [] }

noncomputable def rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads

theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers_holds_complex :
    rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers "e" (some (↑Real.pi / 2)) := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers, rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]
  · scaled_x_defined [rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers, rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers : CalculusRule := { rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts with
  id := "integration.rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions
  offCutComplex := [] }

noncomputable def rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads

theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers_holds_complex :
    rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers "e" (some 0) := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers, rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]
  · scaled_x_defined [rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers, rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers : CalculusRule := { rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts with
  id := "integration.rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.conditions
  offCutComplex := [] }

noncomputable def rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts.heads

theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers_holds_complex :
    rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers "e" (some 0) := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers, rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]
  · scaled_x_defined [rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingIntegralXPowers, rubi04_01_12Rule072XPowerTimesPowerOfLinearInCosOfBinomialRewritingAwayFromBranchCuts]

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers : CalculusRule := { rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts with
  id := "integration.rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.conditions
  offCutComplex := [] }

noncomputable def rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers.heads : List HeadSemantics := rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts.heads

theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers_holds_complex :
    rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers "e" (some (↑Real.pi / 2)) := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers, rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]
  · scaled_x_defined [rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingIntegralXPowers, rubi04_01_12Rule071XPowerTimesPowerOfLinearInSinOfBinomialRewritingAwayFromBranchCuts]

end OSR.Rubi
