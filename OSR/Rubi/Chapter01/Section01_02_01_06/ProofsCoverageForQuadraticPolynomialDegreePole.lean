module

public import OSR.Rubi.Chapter01.Section01_02_01_06.StatedRules001To005
public import OSR.Toolkit.TrinomialOrderSplitting
import OSR.Toolkit.PolynomialHead
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! # Lower a polynomial-weighted quadratic power at degree resonance -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology
open OSR.Toolkit.TrinomialOrderSplitting

local notation "quadraticWeight" => Expr.fn "Pq" (Expr.args [v "x"])
local notation "quadraticX" => v "x"
local notation "quadraticY" => Expr.pow quadraticX (z 2)

/-- The release's polynomial, discriminant and order tests do not imply the degree divisor. -/
def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction with
    id := "integration.rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p:5"
    excluded := []
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [quadraticWeight]) (.args []),
      .ne (add (.pow (v "b") (z 2)) (mul (mul (mul (z (-1)) (z 4)) (v "a")) (v "c"))) (z 0),
      .gt (v "p") (z (-1))] }

def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads

/-- Split the original quadratic base rather than dividing by its weighted degree. -/
def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting : CalculusRule :=
  { rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted with
    id := "integration.rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 P(x) (a+b x+c x^2)^p:5"
    result := result
    integrals := integrals quadraticWeight quadraticX quadraticY
    conditions := [] }

def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting_holds_real :
    rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting.heads .real :=
  chart_holds_real (r := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted) (chartId := "integration.rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting") (W := quadraticWeight) (X := quadraticX) (Y := quadraticY) rfl rfl rfl

theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting_holds_complex :
    rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting.heads .complex :=
  chart_holds_complex (r := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted) (chartId := "integration.rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting") (W := quadraticWeight) (X := quadraticX) (Y := quadraticY) rfl rfl rfl (by decide)

private def witness {K : Type} [RCLike K] (s : String) : K :=
  if s = "p" then -(1 / 2) else if s = "b" then 0 else 1

private def witnessHeads (K : Type) [Field K] [CharZero K] : HeadInterpretation K :=
  { HeadInterpretation.ofList [(isPolynomial.sym, isPolynomialMeaning),
      (polynomialCoefficient.sym, polynomialCoefficientMeaning),
      (polynomialDegree.sym, polynomialDegreeMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem degree_zero {K : Type} [Field K] [Infinite K] :
    ((polynomialOfFunction (fun _ : K => 1)).natDegree : K) = 0 := by
  rw [polynomialOfFunction_eq (p := 1) (by simp)]
  simp

local macro "read_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [witness, witnessHeads, $ts,*, CoverageReading.real, CoverageReading.complex,
    CoverageReading.SourceAt, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments,
    ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts,
    FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, HeadInterpretation.ofList, lookupMeaning, isPolynomialMeaning,
    polynomialCoefficient, polynomialDegree, isPolynomial, polynomialCoefficientMeaning, polynomialDegreeMeaning, degree_zero, DefinedSomewhere, DefinedArguments,
    Defined, eval, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Function.update, assignmentWithIntegralValues, intValue?_eq_some_iff,
    undefinedAtZerosOf, undefinedOnBranchCutsOf, Complex.cpow_natCast, Real.rpow_natCast,
    Complex.div_re, Complex.div_im, Complex.normSq_apply, v, z, add, mul] $loc)

private theorem admits_real : (witnessHeads ℝ).Admits HeadSemantics.real rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.heads := by
  simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads, witnessHeads, HeadInterpretation.Admits,
    HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
    isPolynomialMeaning, polynomialCoefficient, polynomialCoefficientMeaning, polynomialDegree, polynomialDegreeMeaning]

private theorem admits_complex : (witnessHeads ℂ).Admits HeadSemantics.complex rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.heads := by
  simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads, witnessHeads, HeadInterpretation.Admits,
    HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
    isPolynomialMeaning, polynomialCoefficient, polynomialCoefficientMeaning, polynomialDegree, polynomialDegreeMeaning]

private theorem witness_real : (CoverageReading.real (witnessHeads ℝ)).SourceAt rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> read_witness [Int.cast_neg] at ⊢
    exact isPolynomialFunction_one (𝕜 := ℝ) (fun _ => trivial)
  · filter_upwards [real_bases_near_one 2] with t ⟨_, ht, _⟩
    read_witness [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction, ht] at ⊢

private theorem witness_complex : (CoverageReading.complex (witnessHeads ℂ)).SourceAt rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> read_witness [Int.cast_neg] at ⊢
    exact isPolynomialFunction_one (𝕜 := ℂ) (fun _ => trivial)
  · filter_upwards [complex_bases_near_one 2] with t ⟨_, ht, _⟩
    read_witness [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction, ht, Complex.slitPlane_ne_zero ht] at ⊢

/-- At `Pq = 1`, `p = -1/2`, `Q = 1+x²`, the displayed divisor is zero. -/
theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.heads .real := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted) rfl ?_ witness 1 witness_real.1 witness_real.2 ?_
    (h.2 (witnessHeads ℝ) admits_real)
  · intro i hi
    simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · intro Φ hd
    have bad := hd.1.2
    read_witness [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction] at bad

/-- The same order resonance leaves the literal complex result undefined. -/
theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.heads .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted) rfl ?_ witness 1 witness_complex.1 witness_complex.2 ?_
    (h.2 (witnessHeads ℂ) admits_complex).2.2
  · intro i hi
    simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · intro Φ hd
    have bad := hd.1.2
    read_witness [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction] at bad

theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.CoveredByVariants rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.heads [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting] .real :=
  chart_covers_real (chartId := "integration.rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting") (W := quadraticWeight) (X := quadraticX) (Y := quadraticY) admits_real witness_real

theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.CoveredByVariants rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsPrinted.heads [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting] .complex :=
  chart_covers_complex (chartId := "integration.rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByTrinomialOrderSplitting") (W := quadraticWeight) (X := quadraticX) (Y := quadraticY) admits_complex witness_complex (by decide)

end OSR.Rubi
