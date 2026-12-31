module

public import OSR.Rubi.Chapter01.Section01_02_02_05.StatedRules003To008AndUnreleasedRules008To010
public import OSR.Toolkit.TrinomialOrderSplitting
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! # Lower polynomial-weighted quartic powers at a zero leading coefficient -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology
open OSR.Toolkit.TrinomialOrderSplitting

local notation "xSquared" => Expr.pow (v "x") (z 2)
local notation "xFourth" => Expr.pow (v "x") (z 4)
local notation "argWeight" name => Expr.fn name (Expr.args [v "x"])
local notation "evenWeight" name => Expr.fn name (Expr.args [xSquared])

private def witness {K : Type} [RCLike K] (s : String) : K :=
  if s = "c" then 0 else 1

private def witnessHeads (K : Type) [Field K] [CharZero K] : HeadInterpretation K :=
  { HeadInterpretation.ofList [(isPolynomial.sym, isPolynomialMeaning),
      (polynomialCoefficient.sym, polynomialCoefficientMeaning),
      (polynomialDegree.sym, polynomialDegreeMeaning)] with
    fn := fun _ xs => (xs.headD 0) ^ 2
    fnDefined := fun _ _ => True }

private theorem degree_two {K : Type} [Field K] [Infinite K] :
    ((polynomialOfFunction (fun v : K => v ^ 2)).natDegree : K) = 2 := by
  rw [polynomialOfFunction_eq (p := Polynomial.X ^ 2) (by simp)]
  simp

private theorem polynomial_square {K : Type} [Field K] :
    IsPolynomialFunction (⟨fun v : K => v ^ 2, fun _ => True⟩ : PartialFunction K) :=
  ⟨Polynomial.X ^ 2, fun _ => ⟨trivial, by simp⟩⟩

private theorem polynomial_square_ne_zero {K : Type} [Field K] [Infinite K] :
    polynomialOfFunction (fun v : K => v ^ 2) ≠ 0 := by
  rw [polynomialOfFunction_eq (p := Polynomial.X ^ 2) (by simp)]
  exact pow_ne_zero _ Polynomial.X_ne_zero

local macro "read_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [witness, witnessHeads, $ts,*, CoverageReading.real, CoverageReading.complex,
    CoverageReading.SourceAt, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments,
    ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts,
    FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, HeadInterpretation.ofList, lookupMeaning, isPolynomialMeaning,
    polynomialCoefficient, polynomialDegree, isPolynomial, polynomialCoefficientMeaning, polynomialDegreeMeaning, degree_two, DefinedSomewhere, DefinedArguments,
    Defined, eval, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, Function.update, List.headD, assignmentWithIntegralValues, intValue?_eq_some_iff,
    undefinedAtZerosOf, undefinedOnBranchCutsOf, Complex.cpow_natCast, Real.rpow_natCast,
    Complex.div_re, Complex.div_im, Complex.normSq_apply, v, z, add, mul] $loc)

/-- The written degree and order tests do not force the optional quartic coefficient to be nonzero. -/
def rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.5 P(x) (a+b x^2+c x^4)^p.m:8"
    excluded := []
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [argWeight "Px"]) (.args []),
      .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [argWeight "Px"]) (.args [])) (z 1),
      .ne (add (.pow (v "b") (z 2)) (mul (mul (mul (z (-1)) (z 4)) (v "a")) (v "c"))) (z 0),
      .ge (v "p") (z (-1))] }

def rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads

/-- Split the original quartic base rather than dividing by its weighted degree. -/
def rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting : CalculusRule :=
  { rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted with
    id := "integration.rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.5 P(x) (a+b x^2+c x^4)^p.m:8"
    result := result
    integrals := integrals (evenWeight "Px") xSquared xFourth
    conditions := [] }

def rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting_holds_real :
    rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.heads .real :=
  chart_holds_real (r := rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted) (chartId := "integration.rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting") (W := (evenWeight "Px")) (X := xSquared) (Y := xFourth) rfl rfl rfl

theorem rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting_holds_complex :
    rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.heads .complex :=
  chart_holds_complex (r := rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted) (chartId := "integration.rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting") (W := (evenWeight "Px")) (X := xSquared) (Y := xFourth) rfl rfl rfl (by decide)

private theorem admits_release_real : (witnessHeads ℝ).Admits HeadSemantics.real rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads := by
  simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, witnessHeads, HeadInterpretation.Admits,
    HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
    isPolynomialMeaning, polynomialCoefficient, polynomialCoefficientMeaning, polynomialDegree, polynomialDegreeMeaning]

private theorem admits_release_complex : (witnessHeads ℂ).Admits HeadSemantics.complex rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads := by
  simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, witnessHeads, HeadInterpretation.Admits,
    HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
    isPolynomialMeaning, polynomialCoefficient, polynomialCoefficientMeaning, polynomialDegree, polynomialDegreeMeaning]

private theorem witness_release_real : (CoverageReading.real (witnessHeads ℝ)).SourceAt rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> read_witness [Int.cast_neg] at ⊢
    all_goals first | exact polynomial_square (K := ℝ) | exact ⟨polynomial_square, polynomial_square_ne_zero⟩
  · filter_upwards [real_bases_near_one 2] with t ⟨_, ht, _⟩
    read_witness [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction, ht] at ⊢

private theorem witness_release_complex : (CoverageReading.complex (witnessHeads ℂ)).SourceAt rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> read_witness [Int.cast_neg] at ⊢
    all_goals first | exact polynomial_square (K := ℂ) | exact ⟨polynomial_square, polynomial_square_ne_zero⟩
  · filter_upwards [complex_bases_near_one 2] with t ⟨_, ht, _⟩
    read_witness [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction, ht, Complex.slitPlane_ne_zero ht] at ⊢

/-- The displayed divisor is zero for a quadratic base and a weight of degree two in `x²`. -/
theorem rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads .real := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted) rfl ?_ witness 1 witness_release_real.1 witness_release_real.2 ?_
    (h.2 (witnessHeads ℝ) admits_release_real)
  · intro i hi
    simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction] at hi
    subst i
    rfl
  · intro Φ hd
    have bad := hd.1.2
    read_witness [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction] at bad

/-- The same degree drop leaves the literal complex result undefined. -/
theorem rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted) rfl ?_ witness 1 witness_release_complex.1 witness_release_complex.2 ?_
    (h.2 (witnessHeads ℂ) admits_release_complex).2.2
  · intro i hi
    simp [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction] at hi
    subst i
    rfl
  · intro Φ hd
    have bad := hd.1.2
    read_witness [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction] at bad

theorem rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.CoveredByVariants rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting] .real :=
  chart_covers_real (chartId := "integration.rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting") (W := (evenWeight "Px")) (X := xSquared) (Y := xFourth) admits_release_real witness_release_real

theorem rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.CoveredByVariants rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads [rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting] .complex :=
  chart_covers_complex (chartId := "integration.rubi01_02_02_05Rule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting") (W := (evenWeight "Px")) (X := xSquared) (Y := xFourth) admits_release_complex witness_release_complex (by decide)

/-- The written degree and order tests do not force the optional quartic coefficient to be nonzero. -/
def rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.5 P(x) (a+b x^2+c x^4)^p:8"
    excluded := []
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [argWeight "Pq"]) (.args []),
      .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [argWeight "Pq"]) (.args [])) (z 1),
      .ne (add (.pow (v "b") (z 2)) (mul (mul (mul (z (-1)) (z 4)) (v "a")) (v "c"))) (z 0),
      .ge (v "p") (z (-1))] }

def rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads

/-- Split the original quartic base rather than dividing by its weighted degree. -/
def rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting : CalculusRule :=
  { rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted with
    id := "integration.rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.5 P(x) (a+b x^2+c x^4)^p:8"
    result := result
    integrals := integrals (evenWeight "Pq") xSquared xFourth
    conditions := [] }

def rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting_holds_real :
    rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.heads .real :=
  chart_holds_real (r := rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted) (chartId := "integration.rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting") (W := (evenWeight "Pq")) (X := xSquared) (Y := xFourth) rfl rfl rfl

theorem rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting_holds_complex :
    rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting.heads .complex :=
  chart_holds_complex (r := rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted) (chartId := "integration.rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting") (W := (evenWeight "Pq")) (X := xSquared) (Y := xFourth) rfl rfl rfl (by decide)

private theorem admits_legacy_real : (witnessHeads ℝ).Admits HeadSemantics.real rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads := by
  simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, witnessHeads, HeadInterpretation.Admits,
    HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
    isPolynomialMeaning, polynomialCoefficient, polynomialCoefficientMeaning, polynomialDegree, polynomialDegreeMeaning]

private theorem admits_legacy_complex : (witnessHeads ℂ).Admits HeadSemantics.complex rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads := by
  simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction.heads, witnessHeads, HeadInterpretation.Admits,
    HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
    isPolynomialMeaning, polynomialCoefficient, polynomialCoefficientMeaning, polynomialDegree, polynomialDegreeMeaning]

private theorem witness_legacy_real : (CoverageReading.real (witnessHeads ℝ)).SourceAt rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> read_witness [Int.cast_neg] at ⊢
    all_goals first | exact polynomial_square (K := ℝ) | exact ⟨polynomial_square, polynomial_square_ne_zero⟩
  · filter_upwards [real_bases_near_one 2] with t ⟨_, ht, _⟩
    read_witness [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction, ht] at ⊢

private theorem witness_legacy_complex : (CoverageReading.complex (witnessHeads ℂ)).SourceAt rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted witness 1 := by
  constructor
  · intro cond hc
    simp only [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> read_witness [Int.cast_neg] at ⊢
    all_goals first | exact polynomial_square (K := ℂ) | exact ⟨polynomial_square, polynomial_square_ne_zero⟩
  · filter_upwards [complex_bases_near_one 2] with t ⟨_, ht, _⟩
    read_witness [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction, ht, Complex.slitPlane_ne_zero ht] at ⊢

/-- The displayed divisor is zero for a quadratic base and a weight of degree two in `x²`. -/
theorem rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads .real := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted) rfl ?_ witness 1 witness_legacy_real.1 witness_legacy_real.2 ?_
    (h.2 (witnessHeads ℝ) admits_legacy_real)
  · intro i hi
    simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction] at hi
    subst i
    rfl
  · intro Φ hd
    have bad := hd.1.2
    read_witness [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction] at bad

/-- The same degree drop leaves the literal complex result undefined. -/
theorem rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads .complex := by
  intro h
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted) rfl ?_ witness 1 witness_legacy_complex.1 witness_legacy_complex.2 ?_
    (h.2 (witnessHeads ℂ) admits_legacy_complex).2.2
  · intro i hi
    simp [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction] at hi
    subst i
    rfl
  · intro Φ hd
    have bad := hd.1.2
    read_witness [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReduction] at bad

theorem rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted_covered_by_variants_real :
    rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.CoveredByVariants rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting] .real :=
  chart_covers_real (chartId := "integration.rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting") (W := (evenWeight "Pq")) (X := xSquared) (Y := xFourth) admits_legacy_real witness_legacy_real

theorem rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.CoveredByVariants rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionAsPrinted.heads [rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting] .complex :=
  chart_covers_complex (chartId := "integration.rubi01_02_02_05UnreleasedRule008PolynomialInXSquaredTimesQuarticTrinomialPowerReductionByTrinomialOrderSplitting") (W := (evenWeight "Pq")) (X := xSquared) (Y := xFourth) admits_legacy_complex witness_legacy_complex (by decide)

end OSR.Rubi
