module

public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
public import OSR.Rubi.Chapter03.Section03_02_03.ProofsAtProportionalSquareRootArguments
public import OSR.Rubi.Chapter03.Section03_02_03.ProofsWithStationarySquareRootQuotient
public import OSR.Rubi.Chapter03.Section03_02_03.ProofsWithRationalInverseOfSquareRootQuotient

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff,
    Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one,
    assignmentWithSubstitutedIntegralValuesWithPowers, List.lookup, List.head!])

/-- The same written rule at its 4.16.1 list locator. The release writes the
prefactor with `Star`; the list writes the product as `Multiply`. The
integrand, tests, and result are unchanged. -/
def rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16 : CalculusRule :=
  { rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted with
    id := "integration.rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16"
    legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:11" }

/-- At the same stationary quotient the written prefactor divides by zero. -/
theorem rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16_not_holds_real :
    ¬ rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16.HoldsForAllExponents .real :=
  rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted_not_holds_real

/-- The same vanishing prefactor occurs over ℂ. -/
theorem rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16_not_holds_complex :
    ¬ rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16.HoldsForAllExponents .complex :=
  rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted_not_holds_complex

local notation "source" => rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16
local notation "stationary" => rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient
local notation "moving" => rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse

private theorem sameSource : ∀ v ∈ [stationary, moving],
    v.x = (source).x ∧ v.body = (source).body ∧ v.independent = (source).independent := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hv
    exact ⟨rfl, rfl, rfl⟩

/-- The stationary and moving quotient cases exhaust the written source. -/
theorem rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16_covered_by_variants_real :
    CalculusRule.CoveredByVariants source [] [stationary, moving] .real := by
  let env : String → ℝ := fun s => if s = "b" then 0 else if s = "B" then 2 else 1
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real]
    · apply eventually_near_one_of_half_lt_lt_two
      intro v hv _
      have hv0 : 0 < v := lt_trans (by norm_num) hv
      have hw : 0 < 1 + v := by positivity
      have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by positivity
      real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, hv0, hv0.ne', hw, hw.ne', hq, Real.sqrt_ne_zero'.mpr hw, Real.sqrt_ne_zero'.mpr hv0]
      exact Real.rpow_pos_of_pos (Real.sqrt_pos.2 hw) _
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne
      (fun env => env "e" * env "f" + (-1) * (env "d" * env "g")) ?_ ?_
    · intro env t ht hz
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.real, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hz
    · intro env t ht hn
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.real, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse,
        quotientDeterminant, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn

/-- The same split covers the complex source on its principal branches. -/
theorem rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16_covered_by_variants_complex :
    CalculusRule.CoveredByVariants source [] [stationary, moving] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 0 else if s = "B" then 2 else 1
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex]
    · have hv : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
      have hc : ContinuousAt (fun v : ℂ => 1 + v) 1 := by fun_prop
      have hw : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane := hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff] : 1 + (1 : ℂ) ∈ Complex.slitPlane))
      filter_upwards [hv, hw] with v hv hw
      have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by
        rw [show 1 + 2 * v + v ^ 2 = (1 + v) ^ 2 by ring]
        exact pow_ne_zero _ (Complex.slitPlane_ne_zero hw)
      complex_defined [CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, hv, hw, hq, Complex.slitPlane_ne_zero hv, complex_sqrt_eq_zero _ |>.not.mpr (Complex.slitPlane_ne_zero hw), complex_sqrt_one]
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne
      (fun env => env "e" * env "f" + (-1) * (env "d" * env "g")) ?_ ?_
    · intro env t ht hz
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.complex, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hz
    · intro env t ht hn
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.complex, rubi03_02_03Rule015PowerOfLinearInLogOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse,
        quotientDeterminant, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hn

end OSR.Rubi
