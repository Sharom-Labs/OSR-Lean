module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.ReciprocalCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsLocallyConstantFactorRules105To109OfXPowerAndTwoBinomialPowersByRewriting
import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsLocallyConstantFactorRules110To113OfXPowerAndBinomialPowerByRewriting
import OSR.Toolkit.IntegralPowerOrdersAtXCut
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Reciprocal polynomial products on the cut of `x` -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- When `2*n*p` is integral, only the normalized polynomial still needs its cut. -/
def rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder : CalculusRule :=
  { rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder"
    conditions := .int (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) :: rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.conditions
    offCutComplex := rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder.heads : List HeadSemantics :=
  rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder_holds_complex :
    rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_removing_x_cut_of_analytic_power_expressions (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2 ?_
  intro env hc t hx hd
  obtain ⟨hF, hks⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hkept := hks _ List.mem_cons_self
  slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder] at hc hF hkept ⊢
  slope_values [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting] at hc hF
  obtain ⟨hkDefined, k, hk⟩ := hc.2.1
  rw [hc.2.2.1] at hF
  obtain ⟨hShifted, hProd, hNeg, hShiftResidual⟩ := complex_product_power_on_x_cut (E := E) hx hkept.1 hc.1 ⟨k, hk⟩
  have hLeft := (L.defined_sub_int k).2 hF.2.2
  rw [← hk] at hLeft
  have hRight : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := Or.inl hkept.2
  have hRightShift : (PowerExtension.complexWithHeads E).powDefined _
      (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) := Or.inl hkept.2
  refine ⟨⟨⟨⟨hkDefined, hShifted⟩, hF.2.1, hkDefined, hLeft⟩,
    ⟨hkept.1, hkDefined, hRightShift⟩, .inr ?_⟩, ?_⟩
  · simpa using L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hRightShift)
  · exact ⟨⟨(by convert hShiftResidual _ hF.1.1 using 1; ring), hF.1.2⟩, ⟨hkept.1, hRight⟩⟩

/-- When `n*p` is integral, only the normalized polynomial still needs its cut. -/
def rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder : CalculusRule :=
  { rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder"
    conditions := .int (.app2 .mul (.var "n") (.var "p")) :: rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.conditions
    offCutComplex := rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder.heads : List HeadSemantics :=
  rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder_holds_complex :
    rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_removing_x_cut_of_analytic_power_expressions (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2 ?_
  intro env hc t hx hd
  obtain ⟨hF, hks⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hkept := hks _ List.mem_cons_self
  slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder] at hc hF hkept ⊢
  slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hc hF
  obtain ⟨hkDefined, k, hk⟩ := hc.2.1
  rw [hc.2.2.1] at hF
  obtain ⟨hShifted, hProd, hNeg, hShiftResidual⟩ := complex_product_power_on_x_cut (E := E) hx hkept.1.1 hc.1 ⟨k, hk⟩
  have hLeft := (L.defined_sub_int k).2 hF.2.2
  rw [← hk] at hLeft
  have hRight : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := Or.inl hkept.2
  have hRightShift : (PowerExtension.complexWithHeads E).powDefined _
      (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) := Or.inl hkept.2
  obtain ⟨hnz, j, hj⟩ := complex_power_on_cut hx hkept.1.1
  have hinv := L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hkept.1.1)
  rw [show (PowerExtension.complexWithHeads E).pow t (-1 * env "n") =
      (PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow t (env "n")) (-1) by
    rw [hj, show -1 * (j : ℂ) = ((-j : ℤ) : ℂ) by push_cast; ring]
    rw [L.pow.pow_int _ (-j), show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, L.pow.pow_int _ (-1)]
    simp only [L.pow.pow_int, zpow_neg, zpow_neg_one, zpow_one]] at hLeft
  refine ⟨⟨⟨⟨hkDefined, hShifted⟩, ⟨⟨hkept.1.1, .inr (by simpa using hinv)⟩, hkept.1.1⟩, hkDefined, hLeft⟩,
    ⟨hkept.1, hkDefined, hRightShift⟩, .inr ?_⟩, ?_⟩
  · simpa using L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hRightShift)
  · exact ⟨⟨hShiftResidual _ hF.1.1, hF.1.2⟩, ⟨hkept.1, hRight⟩⟩

/-- This variant includes `x = -1` in its open complex domain. -/
theorem rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder_instance : ReciprocalCutInstance rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder := by
  reciprocal_cut_sample [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingIntegralProductOrder, rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewriting]

/-- This variant includes `x = -1` in its open complex domain. -/
theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder_instance : ReciprocalCutInstance rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder := by
  reciprocal_cut_sample [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder, rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]

end OSR.Rubi
