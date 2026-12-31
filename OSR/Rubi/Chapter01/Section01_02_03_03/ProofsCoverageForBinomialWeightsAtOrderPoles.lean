module

public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Toolkit.BinomialPowerWithPolynomialWeight
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Cover the shared coefficient pole in the weighted binomial reductions -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.BinomialPowerWithPolynomialWeight

private def witness {K : Type} [RCLike K] (s : String) : K :=
  if s = "n2" then 2 else if s = "q" then -3 else 1

private theorem positive_real : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ 0 < 1 + t := by
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  exact ⟨ht, by positivity⟩

private theorem positive_complex : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane ∧ 1 + t ∈ Complex.slitPlane := by
  have ht : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num))
  have hb : ContinuousAt (fun t : ℂ => 1 + t) 1 := continuousAt_const.add continuousAt_id
  exact ht.and (hb.eventually (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num))))


local macro "read_case" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [witness, $ts,*, CoverageReading.real, CoverageReading.complex, CoverageReading.SourceAt,
    CoverageReading.AppliesAt, DefinedWithPowers, HasValueOffCuts, ConditionHoldsWithPowers,
    ConditionHoldsWithPrincipalValues, evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.real, PowerExtension.complex,
    PowerExtension.realWithHeads, PowerExtension.complexWithHeads, PrincipalDomain.complex,
    Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Function.update, assignmentWithIntegralValues, List.lookup, List.head!, Complex.cpow_neg_one,
    Real.rpow_neg_one, Complex.cpow_natCast, undefinedAtZerosOf, undefinedOnBranchCutsOf] $loc)

/-- The release selectors and literal coefficient. -/
def rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted : CalculusRule :=
  { rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction with
    id := "integration.rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:19"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- Keep the source powers intact and integrate only the simpler residual factors. -/
def rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate : CalculusRule :=
  { rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted with
    id := "integration.rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:19"
    conditions := movingTests
    result := movingResult true
    integrals := movingIntegrals }

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate_holds_real :
    rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate.HoldsForAllExponents .real :=
  moving InterpretationLaws.real true

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate_holds_complex :
    rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving InterpretationLaws.complex true)

/-- Keep the source powers intact and integrate only the simpler residual factors. -/
def rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial : CalculusRule :=
  { rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted with
    id := "integration.rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:19"
    conditions := stationaryTests
    result := stationaryResult true
    integrals := stationaryIntegrals }

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial_holds_real :
    rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary InterpretationLaws.real true

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial_holds_complex :
    rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex true)

/-- The written order pole occurs with nonzero slope at a regular source point. -/
theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted) rfl ?_ (witness : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction] at hi
    subst i
    rfl
  · intro cond hc
    simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> read_case [Int.cast_neg] at ⊢
  · filter_upwards [positive_real] with t ⟨ht, hb⟩
    read_case [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction, ht, ht.ne', hb, hb.ne'] at ⊢
  · intro Φ
    read_case [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction] at ⊢

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted_covered_by_variants_real :
    rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted.CoveredByVariants [] [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial] .real := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond hc
    simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> read_case [Int.cast_neg] at ⊢
  · filter_upwards [positive_real] with t ⟨ht, hb⟩
    read_case [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction, ht, ht.ne', hb, hb.ne'] at ⊢
  · intro E _ env t ht
    have hn := ht.1 affineOrder (by simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, affineOrder, mul, v, z])
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial, by simp, ?_, ?_⟩
      · intro cond hc
        simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial, stationaryTests, List.mem_singleton] at hc
        subst cond
        read_case [e, v, z, he] at ⊢
      · simpa [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial, CoverageReading.real, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, stationaryIntegrals, HasValueOffCuts, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2
    · refine ⟨rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate, by simp, ?_, ?_⟩
      · intro cond hc
        simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate, movingTests, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl
        · exact hn
        · read_case [e, v, z, he] at ⊢
      · simpa [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate, CoverageReading.real, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, movingIntegrals, HasValueOffCuts, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2

/-- The written order pole occurs with nonzero slope at a regular source point. -/
theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted) rfl ?_ (witness : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction] at hi
    subst i
    rfl
  · intro cond hc
    simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> read_case [Int.cast_neg] at ⊢
  · filter_upwards [positive_complex] with t ⟨ht, hb⟩
    read_case [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction, ht, Complex.slitPlane_ne_zero ht, hb, Complex.slitPlane_ne_zero hb] at ⊢
  · intro Φ
    read_case [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction] at ⊢

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted.CoveredByVariants [] [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond hc
    simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> read_case [Int.cast_neg] at ⊢
  · filter_upwards [positive_complex] with t ⟨ht, hb⟩
    read_case [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction, ht, Complex.slitPlane_ne_zero ht, hb, Complex.slitPlane_ne_zero hb] at ⊢
  · intro E _ env t ht
    have hn := ht.1 affineOrder (by simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, affineOrder, mul, v, z])
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial, by simp, ?_, ?_⟩
      · intro cond hc
        simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial, stationaryTests, List.mem_singleton] at hc
        subst cond
        read_case [e, v, z, he] at ⊢
      · simpa [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAtStationaryBinomial, CoverageReading.complex, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, stationaryIntegrals, HasValueOffCuts, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2
    · refine ⟨rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate, by simp, ?_, ?_⟩
      · intro cond hc
        simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate, movingTests, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl
        · exact hn
        · read_case [e, v, z, he] at ⊢
      · simpa [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionByBinomialCoordinate, CoverageReading.complex, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionAsPrinted, rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, movingIntegrals, HasValueOffCuts, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2

/-- The release selectors and literal coefficient. -/
def rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted : CalculusRule :=
  { rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction with
    id := "integration.rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:20"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- Keep the source powers intact and integrate only the simpler residual factors. -/
def rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate : CalculusRule :=
  { rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted with
    id := "integration.rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:20"
    conditions := movingTests
    result := movingResult false
    integrals := movingIntegrals }

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate_holds_real :
    rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate.HoldsForAllExponents .real :=
  moving InterpretationLaws.real false

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate_holds_complex :
    rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving InterpretationLaws.complex false)

/-- Keep the source powers intact and integrate only the simpler residual factors. -/
def rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial : CalculusRule :=
  { rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted with
    id := "integration.rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:20"
    conditions := stationaryTests
    result := stationaryResult false
    integrals := stationaryIntegrals }

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial_holds_real :
    rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial.HoldsForAllExponents .real :=
  stationary InterpretationLaws.real false

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial_holds_complex :
    rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex false)

/-- The written order pole occurs with nonzero slope at a regular source point. -/
theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted) rfl ?_ (witness : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction] at hi
    subst i
    rfl
  · intro cond hc
    simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> read_case [Int.cast_neg] at ⊢
  · filter_upwards [positive_real] with t ⟨ht, hb⟩
    read_case [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction, ht, ht.ne', hb, hb.ne'] at ⊢
  · intro Φ
    read_case [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction] at ⊢

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted_covered_by_variants_real :
    rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted.CoveredByVariants [] [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial] .real := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond hc
    simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> read_case [Int.cast_neg] at ⊢
  · filter_upwards [positive_real] with t ⟨ht, hb⟩
    read_case [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction, ht, ht.ne', hb, hb.ne'] at ⊢
  · intro E _ env t ht
    have hn := ht.1 affineOrder (by simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, affineOrder, mul, v, z])
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial, by simp, ?_, ?_⟩
      · intro cond hc
        simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial, stationaryTests, List.mem_singleton] at hc
        subst cond
        read_case [e, v, z, he] at ⊢
      · simpa [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial, CoverageReading.real, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, stationaryIntegrals, HasValueOffCuts, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2
    · refine ⟨rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate, by simp, ?_, ?_⟩
      · intro cond hc
        simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate, movingTests, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl
        · exact hn
        · read_case [e, v, z, he] at ⊢
      · simpa [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate, CoverageReading.real, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, movingIntegrals, HasValueOffCuts, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2

/-- The written order pole occurs with nonzero slope at a regular source point. -/
theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted) rfl ?_ (witness : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction] at hi
    subst i
    rfl
  · intro cond hc
    simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> read_case [Int.cast_neg] at ⊢
  · filter_upwards [positive_complex] with t ⟨ht, hb⟩
    read_case [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction, ht, Complex.slitPlane_ne_zero ht, hb, Complex.slitPlane_ne_zero hb] at ⊢
  · intro Φ
    read_case [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction] at ⊢

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted.CoveredByVariants [] [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro cond hc
    simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> read_case [Int.cast_neg] at ⊢
  · filter_upwards [positive_complex] with t ⟨ht, hb⟩
    read_case [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction, ht, Complex.slitPlane_ne_zero ht, hb, Complex.slitPlane_ne_zero hb] at ⊢
  · intro E _ env t ht
    have hn := ht.1 affineOrder (by simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, affineOrder, mul, v, z])
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial, by simp, ?_, ?_⟩
      · intro cond hc
        simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial, stationaryTests, List.mem_singleton] at hc
        subst cond
        read_case [e, v, z, he] at ⊢
      · simpa [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAtStationaryBinomial, CoverageReading.complex, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, stationaryIntegrals, HasValueOffCuts, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2
    · refine ⟨rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate, by simp, ?_, ?_⟩
      · intro cond hc
        simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate, movingTests, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl
        · exact hn
        · read_case [e, v, z, he] at ⊢
      · simpa [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionByBinomialCoordinate, CoverageReading.complex, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionAsPrinted, rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction, CalculusRule.varyingVariables,
          CalculusRule.residualIntegralHoles, movingIntegrals, HasValueOffCuts, Expr.variesWith, Expr.varList, undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2

end OSR.Rubi
