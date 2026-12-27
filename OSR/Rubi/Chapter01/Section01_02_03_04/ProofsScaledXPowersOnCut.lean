module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsLocallyConstantFactorRules110To113OfXPowerAndBinomialPowerByRewriting
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules005To114ByRewriting

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "f" rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m_with_tail E "f" "k" (by decide) (by decide) [_, _] [_, _] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    List.mem_cons_self
    (by
      intro env hc t hd d hmem
      have h_n2 : env "n2" = (2) * env "n" := by
        simpa [exprValue] using hc.2.2.1.2.2
      have h_mn : env "mn" = -env "n" := by
        simpa [exprValue] using hc.2.2.2.1.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simpa [DefinedWithPowers, Expr.closed, evalWithPowers, Function.update, ← h_n2, ← h_mn] using (hd _ List.mem_cons_self)
      · simpa [DefinedWithPowers, Expr.closed, evalWithPowers, Function.update, ← h_n2, ← h_mn] using (hd _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (hold E hE).1 (hold E hE).2

theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers "f" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers, rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
  · scaled_x_defined [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralXPowers, rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "f" rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m_with_tail E "f" "k" (by decide) (by decide) [_, _] [_, _] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    List.mem_cons_self
    (by
      intro env hc t hd d hmem
      have h_n2 : env "n2" = (2) * env "n" := by
        simpa [exprValue] using hc.2.2.1.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simpa [DefinedWithPowers, Expr.closed, evalWithPowers, Function.update, ← h_n2] using (hd _ List.mem_cons_self)
      · simpa [DefinedWithPowers, Expr.closed, evalWithPowers, Function.update, ← h_n2] using (hd _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (hold E hE).1 (hold E hE).2

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers "f" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers, rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting]
  · scaled_x_defined [rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingIntegralXPowers, rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting]

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers : CalculusRule := { rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "f" rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting.heads

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers_holds_complex :
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m_with_tail E "f" "k" (by decide) (by decide) [_, _] [_, _] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    List.mem_cons_self
    (by
      intro env hc t hd d hmem
      have h_n2 : env "n2" = (2) * env "n" := by
        simpa [exprValue] using hc.2.2.1.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simpa [DefinedWithPowers, Expr.closed, evalWithPowers, Function.update, ← h_n2] using (hd _ List.mem_cons_self)
      · simpa [DefinedWithPowers, Expr.closed, evalWithPowers, Function.update, ← h_n2] using (hd _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (hold E hE).1 (hold E hE).2

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers "f" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers, rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting]
  · scaled_x_defined [rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingIntegralXPowers, rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting]

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers : CalculusRule := { rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "f" rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers_holds_complex :
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m_with_tail E "f" "k" (by decide) (by decide) [_, _] [_, _] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro d (rfl | rfl) <;> analytic_power_expression)
    List.mem_cons_self
    (by
      intro env hc t hd d hmem
      have h_mn : env "mn" = -env "n" := by
        simpa [exprValue] using hc.2.2.1.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simpa [DefinedWithPowers, Expr.closed, evalWithPowers, Function.update, ← h_mn] using (hd _ List.mem_cons_self)
      · simpa [DefinedWithPowers, Expr.closed, evalWithPowers, Function.update, ← h_mn] using (hd _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (hold E hE).1 (hold E hE).2

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers "f" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers, rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]
  · scaled_x_defined [rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralXPowers, rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]

end OSR.Rubi
