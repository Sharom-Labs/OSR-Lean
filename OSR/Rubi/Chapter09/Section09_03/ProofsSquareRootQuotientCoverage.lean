module

public import OSR.Rubi.Chapter09.Section09_03.ProofsAtProportionalSquareRootArguments
public import OSR.Rubi.Chapter09.Section09_03.ProofsWithRationalInverseOfSquareRootQuotient
public import OSR.Rubi.Chapter09.Section09_03.ProofsWithStationarySquareRootQuotient
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff,
    Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    PrincipalDomain.complex, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one,
    assignmentWithSubstitutedIntegralValuesWithPowers, List.lookup, List.head!])

/-- The same written pattern and tests at the 4.16.1 locator of the proved cases. -/
def rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16 : CalculusRule :=
  { rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted with
    id := "integration.rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:1" }

def rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16.heads : List HeadSemantics := []

/-- The written prefactor divides by zero at a regular source point. -/
theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16_not_holds_real :
    ¬ rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16.HoldsForAllExponentsWithHeads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16.heads .real :=
  rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted_not_holds_real

/-- The written prefactor divides by zero at a regular source point. -/
theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16_not_holds_complex :
    ¬ rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16.HoldsForAllExponentsWithHeads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16.heads .complex :=
  rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted_not_holds_complex

local notation "source1" => rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16
local notation "stationary1" => rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient
local notation "moving1" => rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse

private theorem sameSource1 : ∀ v ∈ [stationary1, moving1],
    v.x = (source1).x ∧ v.body = (source1).body ∧ v.independent = (source1).independent := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hv
    exact ⟨rfl, rfl, rfl⟩

/-- The stationary and moving quotient cases exhaust the written source domain. -/
theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16_covered_by_variants_real :
    CalculusRule.CoveredByVariants source1 [] [stationary1, moving1] .real := by
  let env : String → ℝ := fun s => if s = "b" then 0 else if s = "B" then 2 else 1
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  refine ⟨by simp, sameSource1, ?_, ?_⟩
  · refine ⟨E, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [
      CoverageReading.real,
      rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16,
      rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted,
      rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env,
      intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
      all_goals exact ⟨1, by norm_num⟩
    · apply eventually_near_one_of_half_lt_lt_two
      intro v hv _
      have hv0 : 0 < v := lt_trans (by norm_num) hv
      have hw : 0 < 1 + v := by positivity
      have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by positivity
      real_defined [
        CoverageReading.real,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env,
        Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args, hv0, hv0.ne', hw, hw.ne', hq,
        Real.sqrt_ne_zero'.mpr hw, Real.sqrt_ne_zero'.mpr hv0]
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne
      (fun env => env "e" * env "f" + (-1) * (env "d" * env "g")) ?_ ?_
    · intro env t ht hz
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.real,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hz
    · intro env t ht hn
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.real,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse,
        quotientDeterminant, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn

/-- The stationary and moving quotient cases exhaust the written source domain. -/
theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16_covered_by_variants_complex :
    CalculusRule.CoveredByVariants source1 [] [stationary1, moving1] .complex := by
  let env : String → ℂ := fun s => if s = "b" then 0 else if s = "B" then 2 else 1
  let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  refine ⟨by simp, sameSource1, ?_, ?_⟩
  · refine ⟨E, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [
      CoverageReading.complex,
      rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16,
      rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted,
      rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env,
      intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
      all_goals exact ⟨1, by norm_num⟩
    · have hv : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
      have hc : ContinuousAt (fun v : ℂ => 1 + v) 1 := by fun_prop
      have hw : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane := hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff] : 1 + (1 : ℂ) ∈ Complex.slitPlane))
      filter_upwards [hv, hw] with v hv hw
      have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by
        rw [show 1 + 2 * v + v ^ 2 = (1 + v) ^ 2 by ring]
        exact pow_ne_zero _ (Complex.slitPlane_ne_zero hw)
      complex_defined [
        CoverageReading.complex,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrintedInVersion4_16,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAsPrinted,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution, env,
        Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args, hv, hw, hq, Complex.slitPlane_ne_zero hv,
        complex_sqrt_eq_zero _ |>.not.mpr (Complex.slitPlane_ne_zero hw), complex_sqrt_one]
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne
      (fun env => env "e" * env "f" + (-1) * (env "d" * env "g")) ?_ ?_
    · intro env t ht hz
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.complex,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hz
    · intro env t ht hn
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.complex,
        rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionWithRationalInverse,
        quotientDeterminant, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hn

/-- The same written pattern and tests at the 4.16.1 locator of the proved cases. -/
def rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16 : CalculusRule :=
  { rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted with
    id := "integration.rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:2" }

def rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16.heads : List HeadSemantics := []

/-- The written prefactor divides by zero at a regular source point. -/
theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16_not_holds_real :
    ¬ rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16.HoldsForAllExponentsWithHeads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16.heads .real :=
  rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted_not_holds_real

/-- The written prefactor divides by zero at a regular source point. -/
theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16_not_holds_complex :
    ¬ rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16.HoldsForAllExponentsWithHeads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16.heads .complex :=
  rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted_not_holds_complex

local notation "source2" => rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16
local notation "stationary2" => rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient
local notation "moving2" => rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionWithRationalInverse

private theorem sameSource2 : ∀ v ∈ [stationary2, moving2],
    v.x = (source2).x ∧ v.body = (source2).body ∧ v.independent = (source2).independent := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hv
    exact ⟨rfl, rfl, rfl⟩

/-- The stationary and moving quotient cases exhaust the written source domain. -/
theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16_covered_by_variants_real :
    CalculusRule.CoveredByVariants source2 [] [stationary2, moving2] .real := by
  let env : String → ℝ := fun s => if s = "b" ∨ s = "d" ∨ s = "f" ∨ s = "A" then 0 else 1
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  refine ⟨by simp, sameSource2, ?_, ?_⟩
  · refine ⟨E, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [
      CoverageReading.real,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution,
      env, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
      all_goals exact ⟨1, by norm_num⟩
    · apply eventually_near_one_of_half_lt_lt_two
      intro v hv _
      have hv0 : 0 < v := lt_trans (by norm_num) hv
      have hw : 0 < 1 + v := by positivity
      have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by positivity
      real_defined [
        CoverageReading.real,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution,
        env, Function.update, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, E,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args, hv0, hv0.ne', hw, hw.ne', hq,
        Real.sqrt_ne_zero'.mpr hw, Real.sqrt_ne_zero'.mpr hv0]
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne
      (fun env => env "e" * env "f" + (-1) * (env "d" * env "g")) ?_ ?_
    · intro env t ht hz
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.real,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hz
    · intro env t ht hn
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.real,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionWithRationalInverse,
        quotientDeterminant, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn

/-- The stationary and moving quotient cases exhaust the written source domain. -/
theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16_covered_by_variants_complex :
    CalculusRule.CoveredByVariants source2 [] [stationary2, moving2] .complex := by
  let env : String → ℂ := fun s => if s = "b" ∨ s = "d" ∨ s = "f" ∨ s = "A" then 0 else 1
  let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  refine ⟨by simp, sameSource2, ?_, ?_⟩
  · refine ⟨E, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [
      CoverageReading.complex,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted,
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution,
      env, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args]
      all_goals exact ⟨1, by norm_num⟩
    · have hv : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
      have hc : ContinuousAt (fun v : ℂ => 1 + v) 1 := by fun_prop
      have hw : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane := hc.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff] : 1 + (1 : ℂ) ∈ Complex.slitPlane))
      filter_upwards [hv, hw] with v hv hw
      have hq : 1 + 2 * v + v ^ 2 ≠ 0 := by
        rw [show 1 + 2 * v + v ^ 2 = (1 + v) ^ 2 by ring]
        exact pow_ne_zero _ (Complex.slitPlane_ne_zero hw)
      complex_defined [
        CoverageReading.complex,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrintedInVersion4_16,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAsPrinted,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution,
        env, Function.update, intValue?_eq_some_iff, FieldInterpretation.complex, PowerExtension.complex, E,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, Expr.args, hv, hw, hq, Complex.slitPlane_ne_zero hv,
        complex_sqrt_eq_zero _ |>.not.mpr (Complex.slitPlane_ne_zero hv), complex_sqrt_one]
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne
      (fun env => env "e" * env "f" + (-1) * (env "d" * env "g")) ?_ ?_
    · intro env t ht hz
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.complex,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hz
    · intro env t ht hn
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.complex,
        rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionWithRationalInverse,
        quotientDeterminant, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using hn

end OSR.Rubi
