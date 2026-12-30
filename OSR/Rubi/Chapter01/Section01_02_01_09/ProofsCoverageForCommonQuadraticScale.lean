module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedLocallyConstantFactor
public import OSR.Toolkit.QuadraticPowersWithCommonScale

@[expose] public section

/-! # Coverage of the written quadratic power split over the reals

The refutation admits the written `PolyQ` selector by taking the
polynomial weight to be one. The repaired reductions are valid for
any defined weight, independently of that selector.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.QuadraticPowersWithCommonScale

local macro "read_scale" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Function.update,
    scaleWitness, witnessInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers] $loc)

abbrev polyTest : Condition := .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [.fn "Px" (.args [x])]) (.args [])

/-- The written selectors, without requiring nonzero constant terms. -/
def rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted : CalculusRule :=
  { atWrittenConditions rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting [polyTest] with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q:2" }

noncomputable def rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.heads : List HeadSemantics := [Heads.isPolynomial]

private theorem rule002_reads_weight (E : HeadInterpretation ℝ) : ReadsWeight E rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.body (.fn "Px" (.args [x])) := by
  dsimp only [ReadsWeight]
  intro env t h
  refine ⟨h.1.1, h.1.2, h.2, ?_⟩
  simp [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting, exprValue, Function.update, mul_rotate]

/-- Both constant terms vanish: combine the powers of the common variable. -/
def rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable : CalculusRule := byFactoringVariable rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted (.fn "Px" (.args [x]))

/-- A nonzero second constant term identifies the proportionality ratio. -/
def rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers : CalculusRule := byMergingProportionalPowers rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted (.fn "Px" (.args [x]))

noncomputable def rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable.heads : List HeadSemantics := []
noncomputable def rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.heads : List HeadSemantics := []

theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable_holds_real :
    rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable.heads .real :=
  ⟨by simp [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable.heads, AllHeadsHaveMeaning], fun E _ => zero_reduction E (rule002_reads_weight E)⟩

theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers_holds_real :
    rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.heads .real :=
  ⟨by simp [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.heads, AllHeadsHaveMeaning], fun E _ => scaled_reduction E (rule002_reads_weight E)⟩

private theorem rule002_regular_witness (E : HeadInterpretation ℝ) (hE : E.Admits HeadSemantics.real rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.heads) :
    (CoverageReading.real (witnessInterpretation E)).SourceAt rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted scaleWitness 1 := by
  refine ⟨?_, ?_⟩
  · intro cond h
    simp only [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted, atWrittenConditions, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · apply scale_witness_satisfies E cond
      simpa only [writtenConditions, List.mem_append] using h
    · have hp := (hE Heads.isPolynomial (by simp [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.heads]) _ rfl)
      have hpoly := (hp [⟨fun _ => 1, fun _ => True⟩] []).2
        (show Heads.IsPolynomialFunction (⟨fun _ => 1, fun _ => True⟩ : PartialFunction ℝ) from
          ⟨1, fun _ => ⟨trivial, by simp⟩⟩)
      simpa [polyTest, CoverageReading.real, ConditionHoldsWithPowers,
        DefinedSomewhereWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, evalBodies,
        evalArgumentsWithPowers, evalWithPowers, Function.update, witnessInterpretation,
        DefinedWithPowers, DefinedArgumentsWithPowers, Heads.isPolynomial,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, x] using hpoly
  · have h1 : ContinuousAt (fun x : ℝ => x + x^2) 1 := by fun_prop
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
      h1.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t ht hQ
    read_scale [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted, atWrittenConditions, rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting, ht, hQ] at ⊢

/-- At `x = 1`, take `a = c = d = 0`, `b = 1`, `p = -3/2`, and `q = 1/2`.
The source is defined nearby, but the written prefactor divides by a power of the zero second quadratic. -/
theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.heads h.1
  have hw := rule002_regular_witness E hE
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted) rfl ?_ scaleWitness 1
    hw.1 hw.2 (fun Φ => scale_witness_result_undefined E Φ) (h.2 (witnessInterpretation E) hE)
  intro j hj
  simp [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted, atWrittenConditions, rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at hj
  subst j
  rfl

theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.heads [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable, rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.heads (by simp [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.heads, AllHeadsHaveMeaning, Heads.isPolynomial])
    exact ⟨witnessInterpretation E, scaleWitness, 1, hE, rule002_regular_witness E hE⟩
  · intro E _
    exact scale_cases_cover (r := {rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting with legacyId := rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingAsPrinted.legacyId}) (extra := [polyTest]) rfl rfl rule002_reads_weight E

end OSR.Rubi
