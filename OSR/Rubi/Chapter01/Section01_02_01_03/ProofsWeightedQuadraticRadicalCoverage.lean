module

public import OSR.Toolkit.VariantCoverage
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsWeightedRepeatedQuadraticRadical
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsWeightedConstantQuadraticRadical
import OSR.FractionalPower.RealCounterexample

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open Filter Topology
open WeightedQuadraticRadical (v i add mul)

/-! The nonzero-discriminant, repeated-root, and constant charts exhaust every
quadratic, including those of lower degree. The written rules have no
nonzero-discriminant test. -/

/-- The written equation saying the affine and quadratic factors share a root. -/
def weightedRadicalSharedRootTest : Condition :=
  .eq (add (add (mul (v "c") (.pow (v "d") (i 2)))
    (mul (mul (mul (i (-1)) (v "b")) (v "d")) (v "e")))
    (mul (v "a") (.pow (v "e") (i 2)))) (i 0)

private theorem quadraticCharts {K : Type} [Field K] (a b c : K) :
    (b = 0 ∧ c = 0) ∨ (b ^ 2 + (-4) * a * c = 0 ∧ c ≠ 0) ∨
      b ^ 2 + (-4) * a * c ≠ 0 := by
  by_cases h : b ^ 2 + (-4) * a * c = 0
  · by_cases hc : c = 0
    · exact Or.inl ⟨(pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simpa [hc] using h), hc⟩
    · exact Or.inr (Or.inl ⟨h, hc⟩)
  · exact Or.inr (Or.inr h)

/-- The 4.16.1 source tests, without the implementation guards on the written result. -/
def rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten : CalculusRule := { rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction with
  id := "integration.rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten"
  conditions := [weightedRadicalSharedRootTest, .int (v "m"), .gt (v "m") (i 0),
    .int (v "n"), .gt (v "n") (i 0)] }

/-- The three quadratic charts cover the written source over ℝ. -/
theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten []
      [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic,
       rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
       rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, rfl, rfl⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, rfl, rfl⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl, rfl, rfl⟩
  · let env : String → ℝ := fun s => if s = "b" then 2 else 1
    refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, CoverageReading.real,
          FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, env,
        weightedRadicalSharedRootTest, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.real]
    · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
        continuousAt_id.eventually (lt_mem_nhds (by norm_num))
      have hl : ∀ᶠ x : ℝ in 𝓝 1, 0 < (1 + x) :=
        (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
      have hq : ∀ᶠ x : ℝ in 𝓝 1, 0 < (1 + 2 * x + x ^ 2) :=
        (show ContinuousAt (fun x : ℝ => 1 + 2 * x + x ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
      filter_upwards [hx, hl, hq] with x hx hl hq
      real_defined [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, CoverageReading.real,
          FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, env,
          DefinedWithPowers, Function.update, evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real,
          hx, hl, hq, hx.ne', hl.ne', hq.ne', Real.rpow_ne_zero]
  · intro E _ env x hs
    rcases quadraticCharts (env "a") (env "b") (env "c") with hc | hr | hd
    · refine ⟨_, List.mem_cons_self, ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic,
        ConstantQuadraticRadical.rewrite, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_natCast] using hc
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
        RepeatedQuadraticRadical.rewrite, WeightedQuadraticRadical.discriminant,
        CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_natCast] using hr
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts,
        WeightedQuadraticRadical.rewrite, WeightedQuadraticRadical.discriminant,
        CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_natCast] using hd

/-- The three quadratic charts cover the written source over ℂ. -/
theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten []
      [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic,
       rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
       rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, rfl, rfl⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, rfl, rfl⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl, rfl, rfl⟩
  · let env : String → ℂ := fun s => if s = "b" then 2 else 1
    refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, CoverageReading.complex,
          FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, env,
        weightedRadicalSharedRootTest, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.complex]
    · have hx : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
        continuousAt_id.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
      have hl : ∀ᶠ x : ℂ in 𝓝 1, (1 + x) ∈ Complex.slitPlane :=
        (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
      have hq : ∀ᶠ x : ℂ in 𝓝 1, (1 + 2 * x + x ^ 2) ∈ Complex.slitPlane :=
        (show ContinuousAt (fun x : ℂ => 1 + 2 * x + x ^ 2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
      filter_upwards [hx, hl, hq] with x hx hl hq
      norm_num [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, CoverageReading.complex,
          FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, env,
          HasValueOffCuts, Function.update, evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.complex, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
          hx, hl, hq, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hl, Complex.slitPlane_ne_zero hq, Complex.cpow_ne_zero_iff, Complex.cpow_natCast, Complex.cpow_neg_one]
  · intro E _ env x hs
    rcases quadraticCharts (env "a") (env "b") (env "c") with hc | hr | hd
    · refine ⟨_, List.mem_cons_self, ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtConstantQuadratic,
        ConstantQuadraticRadical.rewrite, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast] using hc
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
        RepeatedQuadraticRadical.rewrite, WeightedQuadraticRadical.discriminant,
        CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast] using hr
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionByParts,
        WeightedQuadraticRadical.rewrite, WeightedQuadraticRadical.discriminant,
        CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast] using hd

/-- The 4.16.1 source tests, without the implementation guards on the written result. -/
def rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten : CalculusRule := { rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction with
  id := "integration.rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten"
  conditions := [weightedRadicalSharedRootTest, .int (v "m"), .gt (v "m") (i 0),
    .int (v "n"), .gt (i 0) (v "n")] }

/-- The three quadratic charts cover the written source over ℝ. -/
theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten []
      [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic,
       rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
       rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, rfl, rfl⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, rfl, rfl⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl, rfl, rfl⟩
  · let env : String → ℝ := fun s => if s = "b" then 2 else if s = "n" then -1 else 1
    refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, CoverageReading.real,
          FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, env,
        weightedRadicalSharedRootTest, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.real]
    · have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x :=
        continuousAt_id.eventually (lt_mem_nhds (by norm_num))
      have hl : ∀ᶠ x : ℝ in 𝓝 1, 0 < (1 + x) :=
        (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
      have hq : ∀ᶠ x : ℝ in 𝓝 1, 0 < (1 + 2 * x + x ^ 2) :=
        (show ContinuousAt (fun x : ℝ => 1 + 2 * x + x ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
      filter_upwards [hx, hl, hq] with x hx hl hq
      real_defined [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, CoverageReading.real,
          FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, env,
          DefinedWithPowers, Function.update, evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real,
          hx, hl, hq, hx.ne', hl.ne', hq.ne', Real.rpow_ne_zero]
  · intro E _ env x hs
    rcases quadraticCharts (env "a") (env "b") (env "c") with hc | hr | hd
    · refine ⟨_, List.mem_cons_self, ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic,
        ConstantQuadraticRadical.rewrite, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_natCast] using hc
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
        RepeatedQuadraticRadical.rewrite, WeightedQuadraticRadical.discriminant,
        CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_natCast] using hr
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts,
        WeightedQuadraticRadical.rewrite, WeightedQuadraticRadical.discriminant,
        CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_natCast] using hd

/-- The three quadratic charts cover the written source over ℂ. -/
theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten []
      [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic,
       rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
       rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, rfl, rfl⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨rfl, rfl, rfl⟩
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl, rfl, rfl⟩
  · let env : String → ℂ := fun s => if s = "b" then 2 else if s = "n" then -1 else 1
    refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, CoverageReading.complex,
          FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, env,
        weightedRadicalSharedRootTest, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.complex]
    · have hx : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
        continuousAt_id.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
      have hl : ∀ᶠ x : ℂ in 𝓝 1, (1 + x) ∈ Complex.slitPlane :=
        (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
      have hq : ∀ᶠ x : ℂ in 𝓝 1, (1 + 2 * x + x ^ 2) ∈ Complex.slitPlane :=
        (show ContinuousAt (fun x : ℂ => 1 + 2 * x + x ^ 2) 1 by fun_prop).eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
      filter_upwards [hx, hl, hq] with x hx hl hq
      norm_num [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, CoverageReading.complex,
          FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, env,
          HasValueOffCuts, Function.update, evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.complex, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
          hx, hl, hq, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hl, Complex.slitPlane_ne_zero hq, Complex.cpow_ne_zero_iff, Complex.cpow_natCast, Complex.cpow_neg_one]
  · intro E _ env x hs
    rcases quadraticCharts (env "a") (env "b") (env "c") with hc | hr | hd
    · refine ⟨_, List.mem_cons_self, ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtConstantQuadratic,
        ConstantQuadraticRadical.rewrite, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast] using hc
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
        RepeatedQuadraticRadical.rewrite, WeightedQuadraticRadical.discriminant,
        CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast] using hr
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, hs.2⟩
      simpa [rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionByParts,
        WeightedQuadraticRadical.rewrite, WeightedQuadraticRadical.discriminant,
        CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast] using hd

end OSR.Rubi
