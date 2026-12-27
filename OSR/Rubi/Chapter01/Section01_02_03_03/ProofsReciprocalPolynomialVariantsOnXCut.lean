module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.ReciprocalCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsLocallyConstantFactorRules052To055WithPowersOfBinomialByRewriting
import OSR.Rubi.Chapter01.Section01_02_03_03.ProofsLocallyConstantFactorRules056To058WithPowersOfBinomialByRewriting
import OSR.Toolkit.IntegralPowerOrdersAtXCut
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Reciprocal polynomial products on the cut of `x` -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- When `2*n*p` is integral, only the normalized polynomial still needs its cut. -/
def rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder : CalculusRule :=
  { rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder"
    conditions := .int (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) :: rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.conditions
    offCutComplex := rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder.heads : List HeadSemantics :=
  rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder_holds_complex :
    rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_removing_x_cut_of_analytic_power_expressions (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2 ?_
  intro env hc t hx hd
  obtain ⟨hF, hks⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hkept := hks _ List.mem_cons_self
  slope_values [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder] at hc hF hkept ⊢
  slope_values [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting] at hc hF
  obtain ⟨hkDefined, k, hk⟩ := hc.2.1
  rw [hc.2.2.1, hc.2.2.2.1, hc.2.2.1] at hF
  rw [show 2 * (-1 * env "n") = -2 * env "n" by ring] at hF
  obtain ⟨hShifted, hProd, hNeg, hShiftResidual⟩ := complex_product_power_on_x_cut (E := E) hx hkept.1.2 hc.1 ⟨k, hk⟩
  have hLeft := (L.defined_sub_int k).2 hF.2.2
  rw [← hk] at hLeft
  have hRight : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := Or.inl hkept.2
  have hRightShift : (PowerExtension.complexWithHeads E).powDefined _
      (env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"]) := Or.inl hkept.2
  refine ⟨⟨⟨⟨hkDefined, hShifted⟩, hF.2.1, hkDefined, hLeft⟩,
    ⟨hkept.1, hkDefined, hRightShift⟩, .inr ?_⟩, ?_⟩
  · simpa using L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hRightShift)
  · exact ⟨⟨(by convert hNeg using 1; ring), hF.1⟩, ⟨hkept.1, hRight⟩⟩

/-- When `n*p` is integral, only the normalized polynomial still needs its cut. -/
def rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder : CalculusRule :=
  { rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder"
    conditions := .int (.app2 .mul (.var "n") (.var "p")) :: rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.conditions
    offCutComplex := rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder.heads : List HeadSemantics :=
  rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder_holds_complex :
    rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_removing_x_cut_of_analytic_power_expressions (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2 ?_
  intro env hc t hx hd
  obtain ⟨hF, hks⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hkept := hks _ List.mem_cons_self
  slope_values [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder] at hc hF hkept ⊢
  slope_values [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting] at hc hF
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
  · exact ⟨⟨hNeg, hF.1⟩, ⟨hkept.1, hRight⟩⟩

/-- When `2*n*p` is integral, only the normalized polynomial still needs its cut. -/
def rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder : CalculusRule :=
  { rubi01_02_03_03Rule056TwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder"
    conditions := .int (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) :: rubi01_02_03_03Rule056TwoBinomialPowersRewriting.conditions
    offCutComplex := rubi01_02_03_03Rule056TwoBinomialPowersRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder.heads : List HeadSemantics :=
  rubi01_02_03_03Rule056TwoBinomialPowersRewriting.heads

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder_holds_complex :
    rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_02_03_03Rule056TwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_removing_x_cut_of_analytic_power_expressions (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2 ?_
  intro env hc t hx hd
  obtain ⟨hF, hks⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hkept := hks _ List.mem_cons_self
  slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder] at hc hF hkept ⊢
  slope_values [rubi01_02_03_03Rule056TwoBinomialPowersRewriting] at hc hF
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
  · exact ⟨⟨(by convert hNeg using 1; ring), hF.1⟩, ⟨hkept.1, hRight⟩⟩

/-- This variant includes `x = -1` in its open complex domain. -/
theorem rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder_instance : ReciprocalCutInstance rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder := by
  reciprocal_cut_sample [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingIntegralProductOrder, rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewriting]

/-- This variant includes `x = -1` in its open complex domain. -/
theorem rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder_instance : ReciprocalCutInstance rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder := by
  reciprocal_cut_sample [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingIntegralProductOrder, rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewriting]

/-- This variant includes `x = -1` in its open complex domain. -/
theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder_instance : ReciprocalCutInstance rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder := by
  reciprocal_cut_sample [rubi01_02_03_03Rule056TwoBinomialPowersRewritingIntegralProductOrder, rubi01_02_03_03Rule056TwoBinomialPowersRewriting]

end OSR.Rubi
