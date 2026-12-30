module

public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.QuadraticPowersWithCommonScale

@[expose] public section

/-! # Coverage of the written quadratic power split over the reals

The third polynomial is an untouched weight in either chart. The
full quadratic and the even quadratic differ only in that weight.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.QuadraticPowersWithCommonScale

local macro "read_scale" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Function.update,
    scaleWitness, witnessInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers] $loc)

/-- The written selectors, without requiring nonzero constant terms. -/
def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted : CalculusRule :=
  { atWrittenConditions rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting [] with
    legacyId := rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.legacyId }

noncomputable def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted.heads : List HeadSemantics := []

private theorem rule003_reads_weight (E : HeadInterpretation ℝ) : ReadsWeight E rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.body (quad "A" "B" "C") := by
  dsimp only [ReadsWeight]
  intro env t h
  refine ⟨h.2, h.1.1, h.1.2, ?_⟩
  simp [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting, exprValue, Function.update]

/-- Both constant terms vanish: combine the powers of the common variable. -/
def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByFactoringVariable : CalculusRule := byFactoringVariable rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted (quad "A" "B" "C")

/-- A nonzero second constant term identifies the proportionality ratio. -/
def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByMergingProportionalPowers : CalculusRule := byMergingProportionalPowers rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted (quad "A" "B" "C")

noncomputable def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByFactoringVariable.heads : List HeadSemantics := []
noncomputable def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByMergingProportionalPowers.heads : List HeadSemantics := []

theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByFactoringVariable_holds_real :
    rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByFactoringVariable.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByFactoringVariable.heads .real :=
  ⟨by simp [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByFactoringVariable.heads, AllHeadsHaveMeaning], fun E _ => zero_reduction E (rule003_reads_weight E)⟩

theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByMergingProportionalPowers_holds_real :
    rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByMergingProportionalPowers.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByMergingProportionalPowers.heads .real :=
  ⟨by simp [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByMergingProportionalPowers.heads, AllHeadsHaveMeaning], fun E _ => scaled_reduction E (rule003_reads_weight E)⟩

private theorem rule003_regular_witness (E : HeadInterpretation ℝ) :
    (CoverageReading.real (witnessInterpretation E)).SourceAt rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted scaleWitness 1 := by
  refine ⟨?_, ?_⟩
  · intro cond h


    apply scale_witness_satisfies E cond
    simpa only [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted, atWrittenConditions, List.append_nil] using h
  · have h1 : ContinuousAt (fun x : ℝ => x + x^2) 1 := by fun_prop
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
      h1.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t ht hQ
    read_scale [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted, atWrittenConditions, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting, ht, hQ] at ⊢

/-- At `x = 1`, take `a = c = d = 0`, `b = 1`, `p = -3/2`, and `q = 1/2`.
The source is defined nearby, but the written prefactor divides by a power of the zero second quadratic. -/
theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted.heads h.1
  have hw := rule003_regular_witness E
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted) rfl ?_ scaleWitness 1
    hw.1 hw.2 (fun Φ => scale_witness_result_undefined E Φ) (h.2 (witnessInterpretation E) hE)
  intro j hj
  simp [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted, atWrittenConditions, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at hj
  subst j
  rfl

theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted.heads [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByFactoringVariable, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrintedByMergingProportionalPowers] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted.heads (by simp [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted.heads, AllHeadsHaveMeaning])
    exact ⟨witnessInterpretation E, scaleWitness, 1, hE, rule003_regular_witness E⟩
  · intro E _
    exact scale_cases_cover (r := {rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting with legacyId := rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingAsPrinted.legacyId}) (extra := []) rfl rfl rule003_reads_weight E

/-- The written selectors, without requiring nonzero constant terms. -/
def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  { atWrittenConditions rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting [] with
    legacyId := rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.legacyId }

noncomputable def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

private theorem rule004_reads_weight (E : HeadInterpretation ℝ) : ReadsWeight E rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.body (add (v "A") (mul (v "C") (.pow x (OSR.Toolkit.QuadraticPowersWithCommonScale.z 2)))) := by
  dsimp only [ReadsWeight]
  intro env t h
  refine ⟨h.2, h.1.1, h.1.2, ?_⟩
  simp [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting, exprValue, Function.update]

/-- Both constant terms vanish: combine the powers of the common variable. -/
def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByFactoringVariable : CalculusRule := byFactoringVariable rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted (add (v "A") (mul (v "C") (.pow x (OSR.Toolkit.QuadraticPowersWithCommonScale.z 2))))

/-- A nonzero second constant term identifies the proportionality ratio. -/
def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByMergingProportionalPowers : CalculusRule := byMergingProportionalPowers rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted (add (v "A") (mul (v "C") (.pow x (OSR.Toolkit.QuadraticPowersWithCommonScale.z 2))))

noncomputable def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByFactoringVariable.heads : List HeadSemantics := []
noncomputable def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByMergingProportionalPowers.heads : List HeadSemantics := []

theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByFactoringVariable_holds_real :
    rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByFactoringVariable.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByFactoringVariable.heads .real :=
  ⟨by simp [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByFactoringVariable.heads, AllHeadsHaveMeaning], fun E _ => zero_reduction E (rule004_reads_weight E)⟩

theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByMergingProportionalPowers_holds_real :
    rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByMergingProportionalPowers.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByMergingProportionalPowers.heads .real :=
  ⟨by simp [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByMergingProportionalPowers.heads, AllHeadsHaveMeaning], fun E _ => scaled_reduction E (rule004_reads_weight E)⟩

private theorem rule004_regular_witness (E : HeadInterpretation ℝ) :
    (CoverageReading.real (witnessInterpretation E)).SourceAt rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted scaleWitness 1 := by
  refine ⟨?_, ?_⟩
  · intro cond h


    apply scale_witness_satisfies E cond
    simpa only [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted, atWrittenConditions, List.append_nil] using h
  · have h1 : ContinuousAt (fun x : ℝ => x + x^2) 1 := by fun_prop
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
      h1.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t ht hQ
    read_scale [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted, atWrittenConditions, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting, ht, hQ] at ⊢

/-- At `x = 1`, take `a = c = d = 0`, `b = 1`, `p = -3/2`, and `q = 1/2`.
The source is defined nearby, but the written prefactor divides by a power of the zero second quadratic. -/
theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted.heads h.1
  have hw := rule004_regular_witness E
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted) rfl ?_ scaleWitness 1
    hw.1 hw.2 (fun Φ => scale_witness_result_undefined E Φ) (h.2 (witnessInterpretation E) hE)
  intro j hj
  simp [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted, atWrittenConditions, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hj
  subst j
  rfl

theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted.heads [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByFactoringVariable, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrintedByMergingProportionalPowers] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted.heads (by simp [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted.heads, AllHeadsHaveMeaning])
    exact ⟨witnessInterpretation E, scaleWitness, 1, hE, rule004_regular_witness E⟩
  · intro E _
    exact scale_cases_cover (r := {rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting with legacyId := rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingAsPrinted.legacyId}) (extra := []) rfl rfl rule004_reads_weight E

end OSR.Rubi
