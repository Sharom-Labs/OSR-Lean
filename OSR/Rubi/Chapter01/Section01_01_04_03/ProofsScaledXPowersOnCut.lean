module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedRules002To008
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_04_03.ProofsRule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads

theorem rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m E "e" "k1" (by decide) (by decide) [_, _] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    (List.mem_cons_self) (hold E hE).1 (hold E hE).2

theorem rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers "e" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers, rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting]
  · scaled_x_defined [rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralXPowers, rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting]

end OSR.Rubi
