module

public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedLocallyConstantFactor
public import OSR.Toolkit.QuadraticPowersWithCommonScale

@[expose] public section

/-! # Coverage of the written quadratic power split over the reals

The constant terms are also the reference values in the written result.
At the witness they both vanish, but the source is regular: the first
quadratic is `x` and the second is `x+x²`, near `1`. The written integer
part, `-1`, makes the coefficient a pole independently of the residual.

For a nonzero second constant term, the written coefficient equations
make the quadratics proportional. The noninteger source powers enforce
positive bases in the real interpretation. If the second constant term
vanishes, its companion must vanish as well, but the coefficient
equations do not imply proportionality there. The two replacement
results use these separate charts and do not require an integer-part
head to evaluate the repaired coefficient.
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
def rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted : CalculusRule :=
  { atWrittenConditions rubi01_02_01_04Rule003TwoQuadraticPowersRewriting [] with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:3" }

noncomputable def rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted.heads : List HeadSemantics := []

private theorem rule003_reads_weight (E : HeadInterpretation ℝ) : ReadsWeight E rubi01_02_01_04Rule003TwoQuadraticPowersRewriting.body (OSR.Toolkit.QuadraticPowersWithCommonScale.z 1) := by
  dsimp only [ReadsWeight]
  intro env t h
  refine ⟨trivial, h.1, h.2, ?_⟩
  simp [rubi01_02_01_04Rule003TwoQuadraticPowersRewriting, exprValue, Function.update]

/-- Both constant terms vanish: combine the powers of the common variable. -/
def rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByFactoringVariable : CalculusRule := byFactoringVariable rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted (OSR.Toolkit.QuadraticPowersWithCommonScale.z 1)

/-- A nonzero second constant term identifies the proportionality ratio. -/
def rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers : CalculusRule := byMergingProportionalPowers rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted (OSR.Toolkit.QuadraticPowersWithCommonScale.z 1)

noncomputable def rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByFactoringVariable.heads : List HeadSemantics := []
noncomputable def rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.heads : List HeadSemantics := []

theorem rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByFactoringVariable_holds_real :
    rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByFactoringVariable.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByFactoringVariable.heads .real :=
  ⟨by simp [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByFactoringVariable.heads, AllHeadsHaveMeaning], fun E _ => zero_reduction E (rule003_reads_weight E)⟩

theorem rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers_holds_real :
    rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.heads .real :=
  ⟨by simp [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.heads, AllHeadsHaveMeaning], fun E _ => scaled_reduction E (rule003_reads_weight E)⟩

private theorem rule003_regular_witness (E : HeadInterpretation ℝ) :
    (CoverageReading.real (witnessInterpretation E)).SourceAt rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted scaleWitness 1 := by
  refine ⟨?_, ?_⟩
  · intro cond h


    apply scale_witness_satisfies E cond
    simpa only [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted, atWrittenConditions, List.append_nil] using h
  · have h1 : ContinuousAt (fun x : ℝ => x + x^2) 1 := by fun_prop
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
      h1.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t ht hQ
    read_scale [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted, atWrittenConditions, rubi01_02_01_04Rule003TwoQuadraticPowersRewriting, ht, hQ] at ⊢

/-- At `x = 1`, take `a = c = d = 0`, `b = 1`, `p = -3/2`, and `q = 1/2`.
The source is defined nearby, but the written prefactor divides by a power of the zero second quadratic. -/
theorem rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted.heads h.1
  have hw := rule003_regular_witness E
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted) rfl ?_ scaleWitness 1
    hw.1 hw.2 (fun Φ => scale_witness_result_undefined E Φ) (h.2 (witnessInterpretation E) hE)
  intro j hj
  simp [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted, atWrittenConditions, rubi01_02_01_04Rule003TwoQuadraticPowersRewriting] at hj
  subst j
  rfl

theorem rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted.heads [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByFactoringVariable, rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted.heads (by simp [rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted.heads, AllHeadsHaveMeaning])
    exact ⟨witnessInterpretation E, scaleWitness, 1, hE, rule003_regular_witness E⟩
  · intro E _
    exact scale_cases_cover (r := {rubi01_02_01_04Rule003TwoQuadraticPowersRewriting with legacyId := rubi01_02_01_04Rule003TwoQuadraticPowersRewritingAsPrinted.legacyId}) (extra := []) rfl rfl rule003_reads_weight E

end OSR.Rubi
