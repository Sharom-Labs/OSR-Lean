module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.ReciprocalCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_01.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegralPowerOrdersAtXCut
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Reciprocal polynomial products on the cut of `x` -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- When `n*p` is integral, only the normalized polynomial still needs its cut. -/
def rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder : CalculusRule :=
  { rubi01_02_03_01Rule011PowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder"
    conditions := .int (.app2 .mul (.var "n") (.var "p")) :: rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.conditions
    offCutComplex := rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder.heads : List HeadSemantics :=
  rubi01_02_03_01Rule011PowerOfXPowerSumRewriting.heads

theorem rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder_holds_complex :
    rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_01Rule011PowerOfXPowerSumRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_removing_x_cut_of_analytic_power_expressions (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2 ?_
  intro env hc t hx hd
  obtain ⟨hF, hks⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hkept := hks _ List.mem_cons_self
  slope_values [rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder] at hc hF hkept ⊢
  slope_values [rubi01_02_03_01Rule011PowerOfXPowerSumRewriting] at hc hF
  obtain ⟨hkDefined, k, hk⟩ := hc.2.1
  rw [hc.2.2.1] at hF
  obtain ⟨hShifted, hProd, hNeg, hShiftResidual⟩ := complex_product_power_on_x_cut (E := E) hx hkept.1.1 hc.1 ⟨k, hk⟩
  have hLeft := (L.defined_sub_int k).2 hF.2
  rw [← hk] at hLeft
  have hRight : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := Or.inl hkept.2
  have hRightShift : (PowerExtension.complexWithHeads E).powDefined _
      (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) := Or.inl hkept.2
  refine ⟨⟨⟨⟨hkDefined, hShifted⟩, hF.1, hkDefined, hLeft⟩,
    ⟨hkept.1, hkDefined, hRightShift⟩, .inr ?_⟩, ?_⟩
  · simpa using L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hRightShift)
  · refine ⟨⟨hkept.1, hRight⟩, hProd, .inr ?_⟩
    simpa using L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hProd)

/-- This variant includes `x = -1` in its open complex domain. -/
theorem rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder_instance : ReciprocalCutInstance rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder := by
  reciprocal_cut_sample [rubi01_02_03_01Rule011PowerOfXPowerSumRewritingIntegralProductOrder, rubi01_02_03_01Rule011PowerOfXPowerSumRewriting]

end OSR.Rubi
