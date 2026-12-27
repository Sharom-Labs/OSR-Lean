module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules005To019
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_04_02.ProofsRules005To019OfXPowerAndPowerOfXPowerSumByRewriting

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers : CalculusRule := { rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "c" rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers_holds_complex :
    rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "c" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers "c" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers, rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting]
  · scaled_x_defined [rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers, rubi01_01_04_02Rule019XPowerTimesPowerOfXPowerSumRewriting]

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers : CalculusRule := { rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "c" rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers_holds_complex :
    rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "c" "k" (by decide) (by decide) [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers "c" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers, rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting]
  · scaled_x_defined [rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers, rubi01_01_04_02Rule015XPowerTimesPowerOfXPowerSumRewriting]

end OSR.Rubi
