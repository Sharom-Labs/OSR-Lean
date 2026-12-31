module

public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedQuarticOrderLowering
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Quartic order lowering at any leading coefficient -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.WeightedQuarticOrderLowering

/-- The written tests do not require the optional leading coefficient to be nonzero. -/
def rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:18"
    conditions := [.ne (add (.pow b (z 2)) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0),
      .gt p (z 0), .gt m (z 1), .int (mul (z 2) p), .or (.int p) (.int m)] }

/-- Subtract the leading Euler term rather than dividing by the leading coefficient. -/
def rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight : CalculusRule :=
  { rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted with
    id := "integration.rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:18"
    conditions := tests
    result := result
    integrals := integrals }

theorem rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight_holds_real :
    rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight.HoldsForAllExponents .real :=
  lower InterpretationLaws.real

theorem rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight_holds_complex :
    rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (lower InterpretationLaws.complex)

private abbrev printed := rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted
private abbrev chart := rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight
private abbrev release := rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction

private def witness {K : Type} [RCLike K] (s : String) : K :=
  if s = "c" then 0 else if s = "m" then 2 else 1

private theorem source_real : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ 0 < 1 + t^2 := by
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  exact ⟨ht, by positivity⟩

private theorem source_complex : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane ∧ 1 + t^2 ∈ Complex.slitPlane := by
  have ht : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num))
  have hq : ContinuousAt (fun t : ℂ => 1 + t^2) 1 := by fun_prop
  exact ht.and (hq.eventually (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num))))

local macro "read_quartic" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [witness, $ts,*, CoverageReading.real, CoverageReading.complex, CoverageReading.SourceAt,
    CoverageReading.AppliesAt, DefinedWithPowers, HasValueOffCuts, ConditionHoldsWithPowers,
    ConditionHoldsWithPrincipalValues, evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.real, PowerExtension.complex,
    PowerExtension.realWithHeads, PowerExtension.complexWithHeads, PrincipalDomain.complex,
    Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Function.update, assignmentWithIntegralValues, List.lookup, List.head!, Complex.cpow_neg_one,
    Real.rpow_neg_one, Complex.cpow_natCast, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    intValue?_eq_some_iff, a, b, c, d, m, p, v, z, add, mul] $loc)

local macro "read_printed" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [printed, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
     List.mem_cons, List.mem_nil_iff, or_false] $loc)

/-- The printed result inverts zero at a regular quadratic specialization. -/
theorem rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := printed) rfl ?_ (witness : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    simp [printed, release, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction] at hi
    subst i
    rfl
  · intro cond hc
    read_printed at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> read_quartic [Int.cast_neg] at ⊢
  · filter_upwards [source_real] with t ⟨ht, hq⟩
    read_quartic [printed, release, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction, ht, hq, ht.ne', hq.ne'] at ⊢
  · intro Φ
    read_quartic [printed, release, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction] at ⊢

/-- The printed divider also has no value over the complex field at the same witness. -/
theorem rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := printed) rfl ?_ (witness : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    simp [printed, release, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction] at hi
    subst i
    rfl
  · intro cond hc
    read_printed at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> read_quartic [Int.cast_neg] at ⊢
  · filter_upwards [source_complex] with t ⟨ht, hq⟩
    read_quartic [printed, release, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction, ht, hq,
      Complex.slitPlane_ne_zero ht, Complex.slitPlane_ne_zero hq] at ⊢
  · intro Φ
    read_quartic [printed, release, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction] at ⊢

local macro "read_chart" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [chart, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight,
    tests, List.mem_singleton] $loc)

/-- The Euler divisor is already nonzero under the printed order tests. -/
theorem rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted.CoveredByVariants []
      [rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight] .real := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro cond hc
    read_printed at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> read_quartic [Int.cast_neg] at ⊢
  · filter_upwards [source_real] with t ⟨ht, hq⟩
    read_quartic [printed, release, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction, ht, hq, ht.ne', hq.ne'] at ⊢
  · intro E _ env t ht
    refine ⟨chart, by simp, ?_, ?_⟩
    · intro cond hc
      read_chart at hc
      subst cond
      have hm := ht.1 (.gt m (z 1)) (by simp [rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted])
      have hp := ht.1 (.gt p (z 0)) (by simp [rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted])
      read_quartic [rate] at hm hp ⊢
      exact rate_ne_zero_real hm hp
    · simpa [CoverageReading.real, chart, printed, release,
        rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight,
        rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
        rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, integrals,
        undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2

/-- Cover the same written tests for principal complex powers. -/
theorem rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted.CoveredByVariants []
      [rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (witness : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro cond hc
    read_printed at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> read_quartic [Int.cast_neg] at ⊢
  · filter_upwards [source_complex] with t ⟨ht, hq⟩
    read_quartic [printed, release, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction, ht, hq,
      Complex.slitPlane_ne_zero ht, Complex.slitPlane_ne_zero hq] at ⊢
  · intro E _ env t ht
    refine ⟨chart, by simp, ?_, ?_⟩
    · intro cond hc
      read_chart at hc
      subst cond
      have hm := ht.1 (.gt m (z 1)) (by simp [rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted])
      have hp := ht.1 (.gt p (z 0)) (by simp [rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted])
      read_quartic [rate] at hm hp ⊢
      exact rate_ne_zero_complex hm.2 hp.2
    · simpa [CoverageReading.complex, chart, printed, release,
        rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionByEulerWeight,
        rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionAsPrinted,
        rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReduction,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, integrals,
        undefinedAtZerosOf, undefinedOnBranchCutsOf] using ht.2

end OSR.Rubi
