module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedConstantFactor
public import OSR.Toolkit.IntegralScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_01_04.ProofsConstantFactor
import OSR.Toolkit.IntegralPowerQuotient
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section
noncomputable section

/-! # Integral powers of scaled bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral order this scaled power does not need a branch cut. -/
def rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder : CalculusRule :=
  { rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder"
    conditions := .int (.var "m") :: rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder.heads : List HeadSemantics :=
  rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads

theorem rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder_holds_complex :
    rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder.HoldsForAllExponentsWithHeads rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_power_quotient (.app2 .mul (.var "f") (.var "x"))
      (.app2 .mul (.var "f") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "f")
      (.var "m") []
    (by decide) (by decide) (by decide)
    (powerOfProductSplits_mul_var (by decide))


theorem rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder_instance :
    IntegralScaleInstance rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.offCutComplex.head! "log" (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_scale_values [rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder, rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting]
  · have hz : ∀ᶠ t : ℂ in 𝓝 (-2), 1 + t ^ 2 ≠ 0 :=
      (show Continuous fun t : ℂ => 1 + t ^ 2 by fun_prop).continuousAt.eventually_ne (by norm_num)
    filter_upwards [isOpen_ne.mem_nhds (show (-2 : ℂ) ≠ 0 by norm_num), hz] with t h0 hz
    integral_scale_values [rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder, rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting]
    have h₂ : (0 < t.re ∨ t.im ≠ 0) ∨ t ≠ 0 ∧ ∃ k : ℤ, (2 : ℂ) = k := .inr ⟨h0, 2, by norm_num⟩
    exact ⟨⟨.inr ⟨h0, 3, by norm_num⟩, h₂, .inr ⟨hz, 3, by norm_num⟩⟩, h₂, h0⟩
  · integral_scale_values [rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingIntegralScaleOrder, rubi03_01_04Rule008XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting]

end OSR.Rubi
