module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsWeightedConstantQuadraticRadical
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsWeightedRepeatedQuadraticRadical
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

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

private theorem quadratic_charts {K : Type} [Field K] (a b c : K) :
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
    rcases quadratic_charts (env "a") (env "b") (env "c") with hc | hr | hd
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
    rcases quadratic_charts (env "a") (env "b") (env "c") with hc | hr | hd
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
    rcases quadratic_charts (env "a") (env "b") (env "c") with hc | hr | hd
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
    rcases quadratic_charts (env "a") (env "b") (env "c") with hc | hr | hd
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

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

private def witness {K : Type} [Ring K] (negative : Bool) (s : String) : K :=
  if s = "b" then 2 else if negative ∧ s = "n" then -1 else 1

private theorem near_real : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ 0 < 1 + t ∧ 0 < 1 + 2*t + t^2 := by
  have hL : ContinuousAt (fun t : ℝ => 1 + t) 1 := by fun_prop
  have hQ : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 1 := by fun_prop
  exact (lt_mem_nhds zero_lt_one).and ((hL.eventually (lt_mem_nhds (by norm_num))).and
    (hQ.eventually (lt_mem_nhds (by norm_num))))

private theorem near_complex : ∀ᶠ t : ℂ in 𝓝 1,
    t ∈ Complex.slitPlane ∧ 1 + t ∈ Complex.slitPlane ∧ 1 + 2*t + t^2 ∈ Complex.slitPlane := by
  have hL : ContinuousAt (fun t : ℂ => 1 + t) 1 := by fun_prop
  have hQ : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 1 := by fun_prop
  have hx : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds (by simp)
  exact hx.and
    ((hL.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num))).and
      (hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num))))

local macro "complex_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
    FieldInterpretation.complex, Function.update, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.cpow_neg_one, Complex.cpow_eq_zero_iff, one_div, assignmentWithIntegralValues])

/-- At `x = 1`, take all parameters one except `b = 2`.
    The source is regular but the first coefficient contains the inverse of the zero shift. -/
theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten
  let env : String → ℝ := witness false
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, env, witness, weightedRadicalSharedRootTest]
  · filter_upwards [near_real] with t ht
    obtain ⟨hx, hl, hq⟩ := ht
    have hp := (Real.rpow_pos_of_pos hq (3 / 2 : ℝ)).ne'
    have hnum := hq.ne'
    have hlin := hl.ne'
    have ht := hx.ne'
    real_defined [r, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, env, witness, hx, hl, hq, hp, hnum, hlin, ht]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, env, witness, assignmentWithIntegralValues]

/-- At `x = 1`, take all parameters one except `b = 2`.
    The source is regular but the first coefficient contains the inverse of the zero shift. -/
theorem rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten
  let env : String → ℂ := witness false
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction] at hi
    subst i
    rfl
  · complex_read [r, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, env, witness, weightedRadicalSharedRootTest]
  · filter_upwards [near_complex] with t ht
    obtain ⟨hx, hl, hq⟩ := ht
    have hnum := Complex.slitPlane_ne_zero hq
    have hp : (1 + 2*t + t^2) ^ (3 / 2 : ℂ) ≠ 0 := fun hz =>
      hnum ((Complex.cpow_eq_zero_iff _ _).mp hz).1
    have hlin := Complex.slitPlane_ne_zero hl
    have ht := Complex.slitPlane_ne_zero hx
    complex_read [r, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, env, witness, hx, hl, hq, hp, hnum, hlin, ht]
  · intro Φ
    complex_read [r, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule031TwoLinearPowersOverQuadraticToThreeHalvesReduction, env, witness, assignmentWithIntegralValues]

/-- At `x = 1`, take all parameters one except `b = 2`, `n = -1`.
    The source is regular but the first coefficient contains the inverse of the zero shift. -/
theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten
  let env : String → ℝ := witness true
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, env, witness, weightedRadicalSharedRootTest]
  · filter_upwards [near_real] with t ht
    obtain ⟨hx, hl, hq⟩ := ht
    have hp := (Real.rpow_pos_of_pos hq (3 / 2 : ℝ)).ne'
    have hnum := hq.ne'
    have hlin := hl.ne'
    have ht := hx.ne'
    real_defined [r, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, env, witness, hx, hl, hq, hp, hnum, hlin, ht]
  · intro Φ
    real_defined [r, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, env, witness, assignmentWithIntegralValues]

/-- At `x = 1`, take all parameters one except `b = 2`, `n = -1`.
    The source is regular but the first coefficient contains the inverse of the zero shift. -/
theorem rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten
  let env : String → ℂ := witness true
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction] at hi
    subst i
    rfl
  · complex_read [r, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, env, witness, weightedRadicalSharedRootTest]
  · filter_upwards [near_complex] with t ht
    obtain ⟨hx, hl, hq⟩ := ht
    have hnum := Complex.slitPlane_ne_zero hq
    have hp : (1 + 2*t + t^2) ^ (3 / 2 : ℂ) ≠ 0 := fun hz =>
      hnum ((Complex.cpow_eq_zero_iff _ _).mp hz).1
    have hlin := Complex.slitPlane_ne_zero hl
    have ht := Complex.slitPlane_ne_zero hx
    complex_read [r, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, env, witness, hx, hl, hq, hp, hnum, hlin, ht]
  · intro Φ
    complex_read [r, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_03Rule032XPowerTimesLinearPowerOverQuadraticToThreeHalvesReduction, env, witness, assignmentWithIntegralValues]

end OSR.Rubi
