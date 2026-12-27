module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules009To039AndVersion4_16Rules004To007
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule039XPowerTimesPowerOfXPowerSumRewriting

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers : CalculusRule := { rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "d" rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers_holds_complex :
    rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m_with_tail E "d" "k" (by decide) (by decide) [_] [_] (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    (by
    simp only [List.mem_singleton]; rintro d rfl; analytic_power_expression)
    List.mem_cons_self
    (by
      intro env hc t hd d hmem
      have h_mn : env "mn" = -env "n" := by
        simpa [exprValue] using hc.2.2.1.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst d
      simpa [DefinedWithPowers, Expr.closed, evalWithPowers, Function.update, ← h_mn] using (hd _ List.mem_cons_self))
    (hold E hE).1 (hold E hE).2

theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers "d" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting]
  · scaled_x_defined [rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingIntegralXPowers, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting]

end OSR.Rubi
