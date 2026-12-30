module

public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedLocallyConstantFactor
public import OSR.Toolkit.QuadraticPowersWithCommonScale

@[expose] public section

/-! # Coverage of the written quadratic power split over the reals

The calculation acts only on the two quadratic powers. The affine
factor with exponent `m` remains in both residual integrands, so a
stationary affine factor needs no special slope guard.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.QuadraticPowersWithCommonScale

local macro "read_scale" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, Function.update,
    scaleWitness, witnessInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers] $loc)

/-- In the release source the affine exponent is a coefficient, not an
    open function of the differentiation variable. Keep the migrated
    statement separate and read the release with its constant exponent. -/
def releaseLinearWeight : CalculusRule :=
  { rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewriting with
    body := mul (mul (.pow (line "g" "h") (v "m")) firstPower) secondPower
    integrals := [("I1", mul (.pow (line "g" "h") (v "m")) scaledResidual)]
    independent := ["g", "h", "m", "a", "b", "c", "p", "d", "e", "f", "q"] }

/-- The written selectors, without requiring nonzero constant terms. -/
def rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted : CalculusRule :=
  { atWrittenConditions releaseLinearWeight [] with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:2" }

noncomputable def rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted.heads : List HeadSemantics := []

private theorem rule002_reads_weight (E : HeadInterpretation ℝ) : ReadsWeight E releaseLinearWeight.body (.pow (line "g" "h") (v "m")) := by
  dsimp only [ReadsWeight]
  intro env t h
  refine ⟨h.1.1, h.1.2, h.2, ?_⟩
  simp [releaseLinearWeight, exprValue, Function.update, mul_rotate]
  ring

/-- Both constant terms vanish: combine the powers of the common variable. -/
def rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable : CalculusRule := byFactoringVariable rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted (.pow (line "g" "h") (v "m"))

/-- A nonzero second constant term identifies the proportionality ratio. -/
def rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers : CalculusRule := byMergingProportionalPowers rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted (.pow (line "g" "h") (v "m"))

noncomputable def rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable.heads : List HeadSemantics := []
noncomputable def rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.heads : List HeadSemantics := []

theorem rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable_holds_real :
    rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable.heads .real :=
  ⟨by simp [rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable.heads, AllHeadsHaveMeaning], fun E _ => zero_reduction E (rule002_reads_weight E)⟩

theorem rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers_holds_real :
    rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.heads .real :=
  ⟨by simp [rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers.heads, AllHeadsHaveMeaning], fun E _ => scaled_reduction E (rule002_reads_weight E)⟩

private theorem rule002_regular_witness (E : HeadInterpretation ℝ) :
    (CoverageReading.real (witnessInterpretation E)).SourceAt rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted scaleWitness 1 := by
  refine ⟨?_, ?_⟩
  · intro cond h


    apply scale_witness_satisfies E cond
    simpa only [rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted, atWrittenConditions, List.append_nil] using h
  · have h1 : ContinuousAt (fun x : ℝ => x + x^2) 1 := by fun_prop
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num),
      h1.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with t ht hQ
    have hL : 0 < 1 + t := by linarith
    read_scale [rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted, atWrittenConditions, releaseLinearWeight, rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewriting, ht, hQ, hL] at ⊢

/-- At `x = 1`, take `a = c = d = 0`, `b = 1`, `p = -3/2`, and `q = 1/2`.
The source is defined nearby, but the written prefactor divides by a power of the zero second quadratic. -/
theorem rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted.heads h.1
  have hw := rule002_regular_witness E
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted) rfl ?_ scaleWitness 1
    hw.1 hw.2 (fun Φ => scale_witness_result_undefined E Φ) (h.2 (witnessInterpretation E) hE)
  intro j hj
  simp [rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted, atWrittenConditions, releaseLinearWeight] at hj
  subst j
  rfl

theorem rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted.heads [rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByFactoringVariable, rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrintedByMergingProportionalPowers] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted.heads (by simp [rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted.heads, AllHeadsHaveMeaning])
    exact ⟨witnessInterpretation E, scaleWitness, 1, hE, rule002_regular_witness E⟩
  · intro E _
    exact scale_cases_cover (r := {releaseLinearWeight with legacyId := rubi01_02_01_05Rule002LinearPowerTimesTwoQuadraticPowersRewritingAsPrinted.legacyId}) (extra := []) rfl rfl rule002_reads_weight E

end OSR.Rubi
