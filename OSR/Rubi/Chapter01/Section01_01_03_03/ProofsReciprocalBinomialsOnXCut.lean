module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.ScaledXCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegralPowerOrdersAtXCut
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Reciprocal binomial products on the cut of `x` -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- When `n*q` is integral, only the normalized binomial still needs its cut. -/
def rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder : CalculusRule :=
  { rubi01_01_03_03Rule073TwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder"
    conditions := .int (.app2 .mul (.var "n") (.var "q")) :: rubi01_01_03_03Rule073TwoBinomialPowersRewriting.conditions
    offCutComplex := rubi01_01_03_03Rule073TwoBinomialPowersRewriting.offCutComplex.drop 1 }

noncomputable def rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder.heads : List HeadSemantics :=
  rubi01_01_03_03Rule073TwoBinomialPowersRewriting.heads

theorem rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder_holds_complex :
    rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder.HoldsForAllExponentsWithHeads
      rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  obtain ⟨hs, hold⟩ := rubi01_01_03_03Rule073TwoBinomialPowersRewriting_holds_off_all_cuts
  refine ⟨hs, fun E hE => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_removing_x_cut_of_analytic_power_expressions (by decide)
    (by analytic_power_expression) (by analytic_power_expression) (by analytic_power_expression)
    (fun env hc => L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2) (hold E hE).1 (hold E hE).2 ?_
  intro env hc t hx hd
  obtain ⟨hF, hks⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hd
  have hkept := hks _ List.mem_cons_self
  slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder] at hc hF hkept ⊢
  slope_values [rubi01_01_03_03Rule073TwoBinomialPowersRewriting] at hc hF
  obtain ⟨hkDefined, k, hk⟩ := hc.2.1
  have hmn := hc.2.2.1
  rw [hmn] at hF
  obtain ⟨hShifted, hProd, -⟩ := complex_product_power_on_x_cut (E := E) hx hkept.1 hc.1 ⟨k, hk⟩
  have hLeft := (L.defined_sub_int k).2 hF.2.2
  rw [← hk] at hLeft
  have hRight : (PowerExtension.complexWithHeads E).powDefined _ (env "q") := Or.inl hkept.2
  have hRightShift : (PowerExtension.complexWithHeads E).powDefined _
      (env "q" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"]) := Or.inl hkept.2
  refine ⟨⟨⟨⟨hkDefined, hShifted⟩, hF.2.1, hkDefined, hLeft⟩,
    ⟨hkept.1, hkDefined, hRightShift⟩, .inr ?_⟩,
    ⟨⟨hF.1, hkept.1, hRight⟩, hProd, .inr ?_⟩⟩
  · simpa using L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hRightShift)
  · simpa using L.pow.int_defined _ (-1) (L.alg.ne_zero _ _ hProd)

def reciprocalExampleEnv (s : String) : ℂ :=
  if s = "n" then 2 else if s = "mn" then -2 else if s = "q" then 3 / 2 else 1

/-- The new domain contains a neighborhood of `x = -1` at `n = 2`, `q = 3/2`.
The old domain excludes its center even though the normalized binomial equals `2` there. -/
theorem rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder_instance :
    let r := rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder
    let I := FieldInterpretation.complex.withHeadInterpretation scaledXExampleHeads
    let P := PowerExtension.complexWithHeads scaledXExampleHeads
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P reciprocalExampleEnv c) ∧
      ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update reciprocalExampleEnv "x" v)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · norm_num [rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder,
      rubi01_01_03_03Rule073TwoBinomialPowersRewriting, reciprocalExampleEnv, scaledXExampleHeads,
      ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  · let r := rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder
    let e := r.offCutComplex.head!
    have hb : AnalyticPowerExpression "x" r.body := by analytic_power_expression
    have he : AnalyticPowerExpression "x" e := by analytic_power_expression
    have hd : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation scaledXExampleHeads)
        (PowerExtension.complexWithHeads scaledXExampleHeads)
        (Function.update reciprocalExampleEnv "x" (-1)) r.body ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation scaledXExampleHeads)
        (PowerExtension.complexWithHeads scaledXExampleHeads)
        (Function.update reciprocalExampleEnv "x" (-1)) e ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation scaledXExampleHeads)
        (PowerExtension.complexWithHeads scaledXExampleHeads)
        (Function.update reciprocalExampleEnv "x" (-1)) e ∈ Complex.slitPlane := by
      norm_num [r, e, rubi01_01_03_03Rule073TwoBinomialPowersRewritingIntegralProductOrder,
        rubi01_01_03_03Rule073TwoBinomialPowersRewriting, reciprocalExampleEnv, Function.update,
        DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_two,
        Complex.cpow_neg, Complex.mem_slitPlane_iff]
      exact ⟨⟨⟨2, by norm_num⟩, ⟨-2, by norm_num⟩⟩, ⟨2, by norm_num⟩⟩
    obtain ⟨ha, hd'⟩ := he.local_complex reciprocalExampleEnv (-1) hd.2.1
    filter_upwards [(hb.local_complex reciprocalExampleEnv (-1) hd.1).2, hd',
      ha.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hd.2.2)] with v hb he hv
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hb, ?_⟩
    intro a ha
    change a ∈ [e] at ha
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨he, hv⟩

end OSR.Rubi
