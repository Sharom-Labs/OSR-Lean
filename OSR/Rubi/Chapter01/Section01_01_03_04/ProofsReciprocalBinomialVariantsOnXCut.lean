module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.ReciprocalCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegralPowerOrdersAtXCut
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Reciprocal binomial products on the cut of `x` -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- When `n*q` is integral, only the normalized binomial still needs its cut. -/
def rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder : CalculusRule :=
  { rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder"
    conditions := .int (.app2 .mul (.var "n") (.var "q")) :: rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting.conditions
    offCutComplex := rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder.heads : List HeadSemantics :=
  rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder_holds_complex :
    rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_removing_x_cut_of_analytic_power_expressions (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2 ?_
  intro env hc t hx hd
  obtain ⟨hF, hks⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hkept := hks _ List.mem_cons_self
  slope_values [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder] at hc hF hkept ⊢
  slope_values [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting] at hc hF
  obtain ⟨hkDefined, k, hk⟩ := hc.2.1
  rw [hc.2.2.1] at hF
  obtain ⟨hShifted, hProd, -, hShiftResidual⟩ := complex_product_power_on_x_cut (E := E) hx hkept.1 hc.1 ⟨k, hk⟩
  have hLeft := (L.defined_sub_int k).2 hF.2.2
  rw [← hk] at hLeft
  have hRight : (PowerExtension.complexWithHeads E).powDefined _ (env "q") := Or.inl hkept.2
  have hRightShift : (PowerExtension.complexWithHeads E).powDefined _
      (env "q" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"]) := Or.inl hkept.2
  refine ⟨⟨⟨⟨hkDefined, hShifted⟩, hF.2.1, hkDefined, hLeft⟩,
    ⟨hkept.1, hkDefined, hRightShift⟩, .inr ?_⟩, ?_⟩
  · simpa using L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hRightShift)
  · exact ⟨⟨hShiftResidual _ hF.1.1, hF.1.2⟩, hkept.1, hRight⟩

/-- When `n*q` is integral, only the normalized binomial still needs its cut. -/
def rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder : CalculusRule :=
  { rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder"
    conditions := .int (.app2 .mul (.var "n") (.var "q")) :: rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting.conditions
    offCutComplex := rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder.heads : List HeadSemantics :=
  rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder_holds_complex :
    rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_removing_x_cut_of_analytic_power_expressions (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2 ?_
  intro env hc t hx hd
  obtain ⟨hF, hks⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hkept := hks _ List.mem_cons_self
  slope_values [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder] at hc hF hkept ⊢
  slope_values [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting] at hc hF
  obtain ⟨hkDefined, k, hk⟩ := hc.2.1
  rw [hc.2.2.1] at hF
  obtain ⟨hShifted, hProd, -, hShiftResidual⟩ := complex_product_power_on_x_cut (E := E) hx hkept.1 hc.1 ⟨k, hk⟩
  have hLeft := (L.defined_sub_int k).2 hF.2.2
  rw [← hk] at hLeft
  have hRight : (PowerExtension.complexWithHeads E).powDefined _ (env "q") := Or.inl hkept.2
  have hRightShift : (PowerExtension.complexWithHeads E).powDefined _
      (env "q" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"]) := Or.inl hkept.2
  refine ⟨⟨⟨⟨hkDefined, hShifted⟩, hF.2.1, hkDefined, hLeft⟩,
    ⟨hkept.1, hkDefined, hRightShift⟩, .inr ?_⟩, ?_⟩
  · simpa using L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hRightShift)
  · exact ⟨⟨hShiftResidual _ hF.1.1, hF.1.2⟩, hkept.1, hRight⟩

/-- This variant includes `x = -1` in its open complex domain. -/
theorem rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder_instance : ReciprocalCutInstance rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder := by
  reciprocal_cut_sample [rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder, rubi01_01_03_04Rule080XPowerTimesTwoBinomialPowersRewriting]

/-- This variant includes `x = -1` in its open complex domain. -/
theorem rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder_instance : ReciprocalCutInstance rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder := by
  reciprocal_cut_sample [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder, rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewriting]

end OSR.Rubi
