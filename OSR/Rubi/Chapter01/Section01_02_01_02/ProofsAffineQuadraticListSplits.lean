module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules026To032WithPowersOfLinear
import OSR.Toolkit.ConditionWeakening

@[expose] public section

/-! When `m + 2p + 2` is integral but `p` is not, the order denominator
`m + p + 1` does not vanish. The list edition has both selectors; the release
edition dropped the nonintegral test. This keeps the coefficient guards
separate from the order guard. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

def affineListOrder := Expr.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)
private def divisor := Expr.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)
def affineListOrderTests : List Condition := [.nint (.var "p"), .int affineListOrder, .gt (.int 0) affineListOrder]

private theorem order_not_resonant {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} {env : String → K}
    (hn : ConditionHoldsWithPowers I P env (.nint (.var "p")))
    (hi : ConditionHoldsWithPowers I P env (.int affineListOrder)) :
    ConditionHoldsWithPowers I P env (.ne divisor (.int 0)) := by
  obtain ⟨k, hk⟩ := hi.2
  have ho : env "m" + 2 * env "p" + 2 = (k : K) := by
    simpa [affineListOrder, evalWithPowers] using (I.toInt?_eq _ _).1 hk
  refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial, ?_⟩
  norm_num [divisor, evalWithPowers]
  intro hz
  apply hn.2
  refine ⟨k - 1, (I.toInt?_eq _ _).2 ?_⟩
  change env "p" = ((k - 1 : ℤ) : K)
  push_cast
  linear_combination ho - hz

private theorem order_conditions {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (coefficients : List Condition) :
    ConditionsImply I P (coefficients ++ affineListOrderTests) (coefficients ++ [.ne divisor (.int 0)]) := by
  intro env h c hc
  rw [List.mem_append, List.mem_singleton] at hc
  obtain hc | rfl := hc
  · exact h _ (List.mem_append_left _ hc)
  · exact order_not_resonant (h _ (List.mem_append_right _ (by simp [affineListOrderTests])))
      (h _ (List.mem_append_right _ (by simp [affineListOrderTests])))

/-- The printed result with its written order tests, on the original coefficient chart. -/
def rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionWithWrittenOrderTests : CalculusRule :=
  {rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction.id ++ "WithWrittenOrderTests"
    conditions := rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction.conditions.take 3 ++ affineListOrderTests}

/-- The written order selectors imply the old denominator test over ℝ. -/
theorem rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionWithWrittenOrderTests_holds_real :
    rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionWithWrittenOrderTests.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <|
    ReductionHoldsForAllExponents.of_implied_conditions (order_conditions (rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction.conditions.take 3))
      (rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real)

/-- The same integer obstruction works over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionWithWrittenOrderTests_holds_complex :
    rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionWithWrittenOrderTests.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    ReductionHoldsForAllExponents.of_implied_conditions (order_conditions (rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction.conditions.take 3))
      (rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex)

/-- The printed result with its written order tests, on the original coefficient chart. -/
def rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenOrderTests : CalculusRule :=
  {rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "WithWrittenOrderTests"
    conditions := rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction.conditions.take 3 ++ affineListOrderTests}

/-- The written order selectors imply the old denominator test over ℝ. -/
theorem rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenOrderTests_holds_real :
    rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenOrderTests.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <|
    ReductionHoldsForAllExponents.of_implied_conditions (order_conditions (rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction.conditions.take 3))
      (rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real)

/-- The same integer obstruction works over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenOrderTests_holds_complex :
    rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionWithWrittenOrderTests.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    ReductionHoldsForAllExponents.of_implied_conditions (order_conditions (rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction.conditions.take 3))
      (rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex)

/-! The coefficient charts are not assumed in the coverage results below.
For example, `e = c = 0` collapses the printed shift divisor without
violating either order test. The affine split still applies. -/

private def listAffineSample {K : Type} [Field K] (k : String) : K :=
  if k = "p" then -3 / 2 else if k = "e" || k = "c" || k = "m" then 0 else 1

private theorem list_affine_real_chart : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
  (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually_mem
    (isOpen_Ioi.mem_nhds (by norm_num))

private theorem list_affine_complex_chart : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))

private theorem list_affine_not_int_real : ¬ ∃ k : ℤ, (-3 / 2 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have h : (2 : ℝ) * k = -3 := by linarith
  have h' : (2 : ℤ) * k = -3 := by exact_mod_cast h
  omega

private theorem list_affine_not_int_complex : ¬ ∃ k : ℤ, (-3 / 2 : ℂ) = k := by
  rintro ⟨k, hk⟩
  have h := congrArg Complex.re hk
  exact list_affine_not_int_real ⟨k, by simpa [Complex.div_re, Complex.normSq_apply] using h⟩

private theorem list_affine_not_integer_real : ∀ k : ℤ, ¬ FieldInterpretation.real.toInt? (-(3 / 2)) = some k := by
  intro k h
  exact list_affine_not_int_real ⟨k, (FieldInterpretation.real.toInt?_eq _ _).1 (by simpa only [neg_div] using h)⟩

private theorem list_affine_not_integer_complex : ∀ k : ℤ, ¬ (-(3 / 2) : ℂ) = k := by
  intro k h
  exact list_affine_not_int_complex ⟨k, by simpa only [neg_div] using h⟩

/-- The list-edition rule before any coefficient or denominator guards are added. -/
def rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction.conditions.take 2 ++ affineListOrderTests}

def rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten.heads : List HeadSemantics := []

/-- The printed shift divisor has no value at the collapsed quadratic, while the source is regular. -/
theorem rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten.heads .real := by
  let r := rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ listAffineSample 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction] at hi
    rcases hi with rfl
    rfl
  · real_defined [r, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    exact list_affine_not_integer_real
  · filter_upwards [list_affine_real_chart] with u hu
    real_defined [r, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hu, hu.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- The printed shift divisor has no value at the collapsed quadratic, while the source is regular. -/
theorem rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten.heads .complex := by
  let r := rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ listAffineSample 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction] at hi
    rcases hi with rfl
    rfl
  · complex_defined [r, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact list_affine_not_integer_complex
  · filter_upwards [list_affine_complex_chart] with u hu
    complex_defined [r, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hu, Complex.slitPlane_ne_zero hu]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Lower the affine power and split its constant and linear terms. -/
def rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten
    (.left .factor (.pow (.app2 .add (binomial "a" "b" (.var "x"))
      (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) "d" "e" (.var "x") (.var "m")

def rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split needs no additional real condition or excluded point. -/
theorem rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting_holds_real :
    rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split needs no additional complex condition or excluded point. -/
theorem rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting_holds_complex :
    rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)


/-- The affine split covers the written real range, including the collapsed coefficient charts. -/
theorem rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, listAffineSample, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [CoverageReading.real, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
      exact list_affine_not_integer_real
    · filter_upwards [list_affine_real_chart] with u hu
      real_defined [CoverageReading.real, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hu, hu.ne']
  · intro E _ env t h
    exact ⟨rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- The affine split covers the written complex range, including the collapsed coefficient charts. -/
theorem rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, listAffineSample, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [CoverageReading.complex, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
      exact list_affine_not_integer_complex
    · filter_upwards [list_affine_complex_chart] with u hu
      complex_defined [CoverageReading.complex, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hu, Complex.slitPlane_ne_zero hu]
  · intro E _ env t h
    exact ⟨rubi01_02_01_02Version4_16Rule031LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- The list-edition rule before any coefficient or denominator guards are added. -/
def rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsWritten"
    conditions := rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction.conditions.take 1 ++ affineListOrderTests}

def rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten.heads : List HeadSemantics := []

/-- The printed shift divisor has no value at the collapsed quadratic, while the source is regular. -/
theorem rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten.heads .real := by
  let r := rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ listAffineSample 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction] at hi
    rcases hi with rfl
    rfl
  · real_defined [r, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    exact list_affine_not_integer_real
  · filter_upwards [list_affine_real_chart] with u hu
    real_defined [r, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hu, hu.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- The printed shift divisor has no value at the collapsed quadratic, while the source is regular. -/
theorem rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten.heads .complex := by
  let r := rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ listAffineSample 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction] at hi
    rcases hi with rfl
    rfl
  · complex_defined [r, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    exact list_affine_not_integer_complex
  · filter_upwards [list_affine_complex_chart] with u hu
    complex_defined [r, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hu, Complex.slitPlane_ne_zero hu]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Lower the affine power and split its constant and linear terms. -/
def rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten
    (.left .factor (.pow (binomial "a" "c" (.pow (.var "x") (.int 2))) (.var "p"))) "d" "e" (.var "x") (.var "m")

def rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split needs no additional real condition or excluded point. -/
theorem rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting_holds_real :
    rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split needs no additional complex condition or excluded point. -/
theorem rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting_holds_complex :
    rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)


/-- The affine split covers the written real range, including the collapsed coefficient charts. -/
theorem rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten [] [rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, listAffineSample, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [CoverageReading.real, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
      exact list_affine_not_integer_real
    · filter_upwards [list_affine_real_chart] with u hu
      real_defined [CoverageReading.real, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hu, hu.ne']
  · intro E _ env t h
    exact ⟨rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- The affine split covers the written complex range, including the collapsed coefficient charts. -/
theorem rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten [] [rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, listAffineSample, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [CoverageReading.complex, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
      exact list_affine_not_integer_complex
    · filter_upwards [list_affine_complex_chart] with u hu
      complex_defined [CoverageReading.complex, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWritten, rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReduction, listAffineSample, affineListOrderTests, affineListOrder, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hu, Complex.slitPlane_ne_zero hu]
  · intro E _ env t h
    exact ⟨rubi01_02_01_02Version4_16Rule032LinearPowerTimesQuadraticBinomialPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

end OSR.Rubi
