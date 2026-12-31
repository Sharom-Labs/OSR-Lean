module

public import OSR.Rubi.Chapter03.Section03_05.ProofsLogOfDegenerateRadical
public import OSR.Rubi.Chapter03.Section03_05.ProofsRules016To019ByReduction -- shake: keep (the exporter checks the nonzero-chart proofs)
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The release conditions without the additional nonzero radicand constant. -/
def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted : CalculusRule :=
  let r := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction
  { r with
    id := r.id ++ "AsPrinted"
    conditions := [r.conditions[0]!, .ne (.var "c") (.int 0), .ne (.var "f") (.int 0)] }

noncomputable def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.heads : List HeadSemantics := []

private def logZeroConstantSample (s : String) : ℝ := if s = "a" then 0 else 1

private theorem log_zero_constant_source (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted logZeroConstantSample 1 := by
  have K := PowerDerivativeLaws.realWithHeads E
  refine ⟨?_, ?_⟩
  · real_defined [CoverageReading.real, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted,
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, logZeroConstantSample, K.pow_two]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    real_defined [CoverageReading.real, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted,
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, logZeroConstantSample, K.pow_two, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, Function.update, intValue?_eq_some_iff, show √(v ^ 2) = v from Real.sqrt_sq hv.le,
      show 0 < 1 + v + v by positivity, sq_nonneg v]

/-- At `a=0`, `c=d=e=f=1` and `x=1`, the source is `log 3`; the denominator of
its written residual is `1 - 1 = 0`, despite the zero coefficient on its primitive. -/
private theorem log_zero_constant_residual_not_holds (result : Expr) :
    ¬ ({ rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted with result }).HoldsForAllExponentsWithHeads
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.heads .real := by
  let r := { rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted with result }
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hs := log_zero_constant_source E
  have hm := h.2 E hE
  have K := PowerDerivativeLaws.realWithHeads E
  change r.HoldsOnDomain _ _ _ _ r.body at hm
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl logZeroConstantSample 1 hs.1 hs.2 rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction.integrals[0] (by simp
    [r, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted,
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction]) ?_ hm
  · real_defined [CoverageReading.real, r, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted,
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, logZeroConstantSample, K.pow_two, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update]

/-- At the regular source point `x=1`, the printed residual divides by zero. -/
theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.heads .real :=
  log_zero_constant_residual_not_holds rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.result

/-- The list copy has the same printed conditions and residual. -/
def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted : CalculusRule :=
  let r := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy
  { r with
    id := r.id ++ "AsPrinted"
    conditions := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.conditions }

noncomputable def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.heads : List HeadSemantics := []

/-- The list copy has the same undefined residual at `x=1`. -/

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted_not_holds_real :
    ¬ rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.HoldsForAllExponentsWithHeads
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.heads .real :=
  log_zero_constant_residual_not_holds rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.result

private theorem log_zero_constant_coverage {r zero nonzero : CalculusRule}
    (hsource : ∀ E : HeadInterpretation ℝ,
      (CoverageReading.real E).SourceAt r logZeroConstantSample 1)
    (hz : ∀ E : HeadInterpretation ℝ, ∀ env t, (CoverageReading.real E).SourceAt r env t →
      env "a" = 0 → (CoverageReading.real E).AppliesAt zero env t)
    (hn : ∀ E : HeadInterpretation ℝ, ∀ env t, (CoverageReading.real E).SourceAt r env t →
      env "a" ≠ 0 → (CoverageReading.real E).AppliesAt nonzero env t)
    (hsame : ∀ v ∈ [zero, nonzero], v.x = r.x ∧ v.body = r.body ∧ v.independent = r.independent) :
    r.CoveredByVariants [] [zero, nonzero] .real := by
  let E := FieldInterpretation.real.ext
  refine ⟨by simp, hsame, ⟨E, logZeroConstantSample, 1, by simp [HeadInterpretation.Admits], hsource E⟩, ?_⟩
  intro E' _
  exact CoverageReading.coversAt_of_eq_or_ne (· "a") (hz E') (hn E')

/-- The regular zero-constant residual and the original nonzero chart cover the real source. -/
theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted_covered_by_variants_real :
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.CoveredByVariants
      [] [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction] .real := by
  apply log_zero_constant_coverage log_zero_constant_source
  · intro E env t h ha
    refine ⟨?_, h.2⟩
    simpa [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant, CoverageReading.real,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using ha
  · intro E env t h ha
    refine ⟨?_, h.2⟩
    have hc := h.1
    change ∀ c ∈ rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted.conditions, (CoverageReading.real E).condition env c at hc
    simp only [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction,
      List.getElem!_cons_zero, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
    simp only [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hc.1, by simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using ha, hc.2⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- The regular zero-constant residual and the original nonzero chart cover the real source. -/
theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted_covered_by_variants_real :
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.CoveredByVariants
      [] [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy] .real := by
  apply log_zero_constant_coverage log_zero_constant_source
  · intro E env t h ha
    refine ⟨?_, h.2⟩
    simpa [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant, CoverageReading.real,
      rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using ha
  · intro E env t h ha
    refine ⟨?_, h.2⟩
    have hc := h.1
    change ∀ c ∈ rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted.conditions, (CoverageReading.real E).condition env c at hc
    simp only [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyAsPrinted, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionAsPrinted, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction,
      List.getElem!_cons_zero, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
    simp only [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hc.1, by simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using ha, hc.2⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩


end OSR.Rubi
