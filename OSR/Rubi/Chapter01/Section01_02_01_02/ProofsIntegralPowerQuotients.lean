module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedConstantFactor
public import OSR.Toolkit.IntegralScaleInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsConstantFactor
import OSR.Toolkit.IntegralPowerQuotient
import OSR.Toolkit.LocallyConstantOffCut

@[expose] public section
noncomputable section

/-! # Integral powers of scaled bases -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral order this scaled power does not need a branch cut. -/
def rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder"
    conditions := .int (.var "m") :: rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder.heads : List HeadSemantics :=
  rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting.heads

theorem rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder_holds_complex :
    rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, -⟩ := rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting_holds_off_all_cuts
  refine ⟨hs, fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_integral_power_quotient (.app2 .mul (.var "e") (.var "x"))
      (.app2 .mul (.var "e") (.var "x"))
      (.var "x")
      (.var "x")
      (.var "e")
      (.var "m") []
    (by decide) (by decide) (by decide)
    (powerOfProductSplits_mul_var (by decide))


theorem rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder_instance :
    IntegralScaleInstance rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting.offCutComplex.head! "" (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_scale_values [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder, rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting]
  · have hz : ∀ᶠ t : ℂ in 𝓝 (-2), 1 + t + t ^ 2 ∈ Complex.slitPlane :=
      (show Continuous fun t : ℂ => 1 + t + t ^ 2 by fun_prop).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [isOpen_ne.mem_nhds (show (-2 : ℂ) ≠ 0 by norm_num), hz] with t h0 hz
    integral_scale_values [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder, rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting]
    exact ⟨.inr ⟨h0, 3, by norm_num⟩, ⟨(intValue?_eq_some_iff _ _).2 (by norm_num),
      .inl (by simpa [Complex.mem_slitPlane_iff, add_assoc] using hz)⟩,
      .inl (by simp [ComplexFunctions.sqrt, Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hz])⟩
  · integral_scale_values [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingIntegralScaleOrder, rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting]

end OSR.Rubi
