module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsAtCenteredQuadratics
public import OSR.Toolkit.AffineWeightIntegrationByParts
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample

@[expose] public section

/-! # Integrating the affine weight instead of dividing by the root separation -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.AffineWeightIntegrationByParts
open OSR.Toolkit.CenteredPowerPrimitive (v z)

/-- Keep the affine weight in the source and replace the result by the polynomial parts chart. -/
def affineWeightChart (r : CalculusRule) (chartId : String) : CalculusRule :=
  { r with
    id := chartId
    conditions := tests
    result := result
    integrals := integrals }

private def witness {K : Type} [RCLike K] (order : K) (s : String) : K :=
  if s = "p" then -2 else if s = "m" then order else if s = "b" then 2 else 1

private theorem quadratic_real : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + 2*t + t^2 :=
  (show ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 by fun_prop).eventually
    (lt_mem_nhds (by norm_num))

private theorem quadratic_complex : ∀ᶠ t : ℂ in 𝓝 0, 1 + 2*t + t^2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem affine_real : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ t : ℂ in 𝓝 0, 1 + t ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "read_weight_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, witness, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, Function.update, intValue?_eq_some_iff])

private theorem covers_real {r : CalculusRule} {chartId : String} (order : ℝ)
    (hg : Condition.ne (v "g") (z 0) ∈ r.conditions)
    (hd : r.offCutReal = [] ∧ r.excluded = [] ∧ r.residualIntegralHoles = ["I1"])
    (hw : (CoverageReading.real .none).SourceAt r (witness order) 0) :
    r.CoveredByVariants [] [affineWeightChart r chartId] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness order, 0, by simp [HeadInterpretation.Admits], hw⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t hs
    refine ⟨affineWeightChart r chartId, by simp, ?_, ?_⟩
    · intro c hc
      have hc' : c = .ne (v "g") (z 0) := by simpa [affineWeightChart, tests] using hc
      rw [hc']
      exact hs.1 _ hg
    · simpa [CoverageReading.real, affineWeightChart, undefinedAtZerosOf, undefinedOnBranchCutsOf,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, hd.1, hd.2.1, hd.2.2, integrals] using hs.2

private theorem covers_complex {r : CalculusRule} {chartId : String} (order : ℂ)
    (hg : Condition.ne (v "g") (z 0) ∈ r.conditions)
    (hd : r.offCutComplex = [] ∧ r.excluded = [] ∧ r.residualIntegralHoles = ["I1"])
    (hw : (CoverageReading.complex .none).SourceAt r (witness order) 0) :
    r.CoveredByVariants [] [affineWeightChart r chartId] .complex := by
  refine ⟨by simp, ?_, ⟨.none, witness order, 0, by simp [HeadInterpretation.Admits], hw⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t hs
    refine ⟨affineWeightChart r chartId, by simp, ?_, ?_⟩
    · intro c hc
      have hc' : c = .ne (v "g") (z 0) := by simpa [affineWeightChart, tests] using hc
      rw [hc']
      exact hs.1 _ hg
    · have hh : (affineWeightChart r chartId).residualIntegralHoles = ["I1"] := rfl

      simp only [CoverageReading.complex, CalculusRule.varyingVariables, hh]

      simpa [CoverageReading.complex, affineWeightChart, undefinedAtZerosOf, undefinedOnBranchCutsOf,
        CalculusRule.varyingVariables, hd.1, hd.2.1, hd.2.2, hh] using hs.2

/-- Integrate the plain affine weight without a quadratic root-separation divisor. -/
def rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight : CalculusRule :=
  { rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted with
    id := "integration.rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:38"
    conditions := tests
    result := result
    integrals := integrals }

theorem rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight_holds_real :
    rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight.HoldsForAllExponents .real :=
  plain InterpretationLaws.real

theorem rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight_holds_complex :
    rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (plain InterpretationLaws.complex)

theorem rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight] .real := by
  refine covers_real (2) (r := rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted) (by simp [rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, v, z]) (by decide) ?_
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_weight_witness [v, z]
  · filter_upwards [quadratic_real, affine_real] with t hq ha
    read_weight_witness [rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction, hq, ha, hq.ne', ha.ne']

theorem rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight] .complex := by
  refine covers_complex (2) (r := rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted) (by simp [rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, v, z]) (by decide) ?_
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_weight_witness [v, z]
  · filter_upwards [quadratic_complex, affine_complex] with t hq ha
    read_weight_witness [rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule038LinearPowerTimesLinearTimesQuadraticPowerReduction, hq, ha, Complex.slitPlane_ne_zero hq, Complex.slitPlane_ne_zero ha]

/-- Integrate the plain affine weight without a quadratic root-separation divisor. -/
def rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight : CalculusRule :=
  { rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted with
    id := "integration.rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:110"
    conditions := tests
    result := result
    integrals := integrals }

theorem rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight_holds_real :
    rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight.HoldsForAllExponents .real :=
  plain InterpretationLaws.real

theorem rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight_holds_complex :
    rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (plain InterpretationLaws.complex)

theorem rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight] .real := by
  refine covers_real (2) (r := rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted) (by simp [rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, v, z]) (by decide) ?_
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_weight_witness [v, z]
  · filter_upwards [quadratic_real, affine_real] with t hq ha
    read_weight_witness [rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction, hq, ha, hq.ne', ha.ne']

theorem rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight] .complex := by
  refine covers_complex (2) (r := rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted) (by simp [rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, v, z]) (by decide) ?_
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_weight_witness [v, z]
  · filter_upwards [quadratic_complex, affine_complex] with t hq ha
    read_weight_witness [rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule039LinearPowerTimesLinearTimesQuadraticPowerReduction, hq, ha, Complex.slitPlane_ne_zero hq, Complex.slitPlane_ne_zero ha]

/-- Integrate the plain affine weight without a quadratic root-separation divisor. -/
def rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight : CalculusRule :=
  { rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted with
    id := "integration.rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:111"
    conditions := tests
    result := result
    integrals := integrals }

theorem rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight_holds_real :
    rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight.HoldsForAllExponents .real :=
  plain InterpretationLaws.real

theorem rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight_holds_complex :
    rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (plain InterpretationLaws.complex)

theorem rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight] .real := by
  refine covers_real (-2) (r := rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted) (by simp [rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, v, z]) (by decide) ?_
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_weight_witness [v, z]
  · filter_upwards [quadratic_real, affine_real] with t hq ha
    read_weight_witness [rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction, hq, ha, hq.ne', ha.ne']

theorem rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.CoveredByVariants [] [rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionByIntegratingAffineWeight] .complex := by
  refine covers_complex (-2) (r := rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted) (by simp [rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, v, z]) (by decide) ?_
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> read_weight_witness [v, z]
  · filter_upwards [quadratic_complex, affine_complex] with t hq ha
    read_weight_witness [rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Rule040LinearPowerTimesLinearTimesQuadraticPowerReduction, hq, ha, Complex.slitPlane_ne_zero hq, Complex.slitPlane_ne_zero ha]

end OSR.Rubi
