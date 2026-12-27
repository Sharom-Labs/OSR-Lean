module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsRules003To081AndVersion4_16Rule071OfXPowerAndTwoBinomialPowersByRewriting

@[expose] public section
noncomputable section

/-! # Scaled-power reductions on the cut of `x` for integral order -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The cut of `x` is unnecessary when the scaled power has integral order. -/
def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers : CalculusRule := { rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers"
  conditions := scaledXIntegralOrder "e" rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting.conditions
  offCutComplex := [] }

noncomputable def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.heads : List HeadSemantics := rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers_holds_complex :
    rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  exact scaled_reduction_across_x_cut_of_integral_m_with_tail E "e" "k" (by decide) (by decide) [_, _] [_, _] (by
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

theorem rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers_instance :
    ScaledXCutInstance rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers "e" none := by
  apply scaledXCutInstance_of_defined
  · analytic_power_expression
  · scaled_x_conditions [rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting]
  · scaled_x_defined [rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingIntegralXPowers, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting]

end OSR.Rubi
