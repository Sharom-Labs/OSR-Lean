module

public import OSR.Rubi.Chapter01.Section01_02_01_06.StatedRules001To005
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-! # Polynomial reduction with no denominator depending on the degree -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

namespace WrittenQuadraticDegree

abbrev v := Expr.var
abbrev z := Expr.int
abbrev x := v "x"
abbrev p := v "p"
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev pw := Expr.pow
abbrev weight := Expr.fn "Pq" (.args [x])
abbrev quad := add (add (v "a") (mul (v "b") x)) (mul (v "c") (pw x (z 2)))
abbrev degree := Expr.bind ⟨"rubi1", "Expon"⟩ "x" (.args [weight]) (.args [])
abbrev leading := Expr.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [weight]) (.args [degree])
abbrev splitPart (s : OpenMathSymbol) := Expr.bind s "x" (.args [weight, quad]) (.args [x])

end WrittenQuadraticDegree

open WrittenQuadraticDegree

/-- Recover the written degree selector without imposing the resulting denominator. -/
def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction with
    id := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .ne (add (pw (v "b") (z 2)) (mul (mul (mul (z (-1)) (z 4)) (v "a")) (v "c"))) (z 0),
      .gt p (z (-1)), .ne (v "b") (z 0), .ne (v "c") (z 0), .ne p (z 0), .ne leading (z 0)]
    excluded := [] }

noncomputable def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads : List HeadSemantics := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads

/-- Divide the weight by the quadratic. A nonzero quotient has degree two less than the weight and
raises the quadratic order by one; the remainder is at most linear. -/
def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision : CalculusRule :=
  { rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten with
    id := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.id ++ "ByPolynomialDivision"
    result := add (v "I1") (v "I2")
    integrals := [("I1", mul (splitPart ⟨"rubi1", "PolynomialQuotient"⟩) (pw quad (add p (z 1)))),
      ("I2", mul (splitPart ⟨"rubi1", "PolynomialRemainder"⟩) (pw quad p))] }

noncomputable def rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads : List HeadSemantics :=
  rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads ++ [Heads.polynomialQuotient, Heads.polynomialRemainder]

set_option linter.unusedSimpArgs false in
private theorem quadratic_weight_division {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (law : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    let r := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision
    ReductionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals := by
  refine law.reductionHolds_of_linear_combination (by decide) fun env hc t h => ?_
  simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction, splitPart,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    eval, Defined, evalArguments, DefinedArguments, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, Function.update] at hc h ⊢
  let f : PartialFunction K := ⟨fun t => I.ext.fn "Pq" [t], fun t => I.ext.fnDefined "Pq" [t]⟩
  let g : PartialFunction K := ⟨fun t => env "a" + env "b" * t + env "c" * t^2, fun _ => True⟩
  have hf : Heads.IsPolynomialFunction f := (hP [f] []).1 (by
    simpa [f, Expr.args, evalBodiesAsFunctionsWithPowers, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers, DefinedArgumentsWithPowers, Heads.isPolynomial] using hc.1.2.2)
  have hg : Heads.IsPolynomialFunction g :=
    ⟨Polynomial.C (env "a") + Polynomial.C (env "b") * Polynomial.X + Polynomial.C (env "c") * Polynomial.X^2,
      fun t => ⟨trivial, by simp [g]⟩⟩
  have hn : g.val t ≠ 0 := law.pow.ne_zero _ _ h.2
  have hsome : ∃ t, f.dom t := ⟨t, h.1⟩
  obtain ⟨hq, hr, hv⟩ := polynomial_division_identity hQ hR hf hg ⟨t, hn⟩ t
  obtain ⟨hp, hp'⟩ := law.pow_shift_int (q := env "p"+1) h.2 1 (by norm_num)
  refine ⟨⟨⟨⟨hsome, hq⟩, hp⟩, ⟨⟨hsome, hr⟩, h.2⟩⟩, ?_⟩
  rw [hp']
  simp only [zpow_one] at ⊢
  change I.ext.fn "Pq" [t] = _ at hv
  rw [hv]
  dsimp [f, g, Heads.polynomialQuotient, Heads.polynomialRemainder]
  ring

theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads,
    Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.polynomialQuotient, Heads.polynomialRemainder],
    fun E h => quadratic_weight_division (InterpretationLaws.realWithHeads E)
      (h Heads.isPolynomial (by simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (h Heads.polynomialQuotient (by simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads]) _ rfl)
      (h Heads.polynomialRemainder (by simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads]) _ rfl)⟩

theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision .complex :=
  .of_off_all_cuts rfl <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads,
    Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.polynomialQuotient, Heads.polynomialRemainder],
    fun E h => quadratic_weight_division (InterpretationLaws.complexWithHeads E)
      (h Heads.isPolynomial (by simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (h Heads.polynomialQuotient (by simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads]) _ rfl)
      (h Heads.polynomialRemainder (by simp [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision.heads]) _ rfl)⟩

private def degreeSample {K : Type} [Field K] (s : String) : K :=
  if s = "p" then -(1/2) else 1

private def degreeModel (K : Type) [Field K] [CharZero K] : HeadInterpretation K :=
  { HeadInterpretation.ofList [(Heads.isPolynomial.sym, Heads.isPolynomialMeaning),
      (Heads.polynomialCoefficient.sym, Heads.polynomialCoefficientMeaning),
      (Heads.polynomialDegree.sym, Heads.polynomialDegreeMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem one_polynomial {K : Type} [Field K] [Infinite K] :
    Heads.polynomialOfFunction (fun _ : K => 1) = 1 := Heads.polynomialOfFunction_eq (fun t => by simp)

private theorem degreeModel_admits_real : (degreeModel ℝ).Admits HeadSemantics.real rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads := by
  intro j hj m hm
  simp only [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> obtain rfl := Option.some.inj hm <;>
    simp [degreeModel, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning,
      Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.polynomialCoefficient, Heads.polynomialCoefficientMeaning,
      Heads.polynomialDegree, Heads.polynomialDegreeMeaning]

local macro "read_degree_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction, degreeSample, degreeModel,
    CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
    Heads.polynomialCoefficient, Heads.polynomialCoefficientMeaning, Heads.polynomialDegree, Heads.polynomialDegreeMeaning,
    Heads.natValue?, one_polynomial, degree, leading, weight, 
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    DefinedSomewhere, evalBodies, evalBodiesAsFunctions, eval, Defined, DefinedArguments, evalArguments, Expr.args, Function.update,
    assignmentWithIntegralValues, intValue?_eq_some_iff, $ts,*])

private theorem degree_source_real :
    (CoverageReading.real (degreeModel ℝ)).SourceAt rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten degreeSample 1 := by
  constructor
  · read_degree_real []
    exact ⟨1, fun t => by read_degree_real []⟩
  have hq : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1+t+t^2 :=
    (show ContinuousAt (fun t : ℝ => 1+t+t^2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hq] with t ht
  read_degree_real [ht, ht.ne']

/-- `Pq = 1` and `p = -1/2` make `degree(Pq) + 2p + 1` zero at a regular source. -/
theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten .real := by
  intro h
  have h' := h.2 (degreeModel ℝ) degreeModel_admits_real
  apply not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten) rfl ?_
    degreeSample 1 degree_source_real.1 degree_source_real.2 ?_ h'
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    rfl
  · intro Φ
    read_degree_real []

/-- Division is valid across the written range, including the zero denominator and `x = 0`. -/
theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision] .real := by
  refine ⟨by simp, ?_, ⟨_, degreeSample, 1, degreeModel_admits_real, degree_source_real⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision, by simp, h.1, h.2⟩

private theorem degreeModel_admits_complex : (degreeModel ℂ).Admits HeadSemantics.complex rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads := by
  intro j hj m hm
  simp only [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction.heads, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> obtain rfl := Option.some.inj hm <;>
    simp [degreeModel, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning,
      Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.polynomialCoefficient, Heads.polynomialCoefficientMeaning,
      Heads.polynomialDegree, Heads.polynomialDegreeMeaning]

local macro "read_degree_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| complex_defined [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten, rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReduction, degreeSample, degreeModel,
    CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
    Heads.polynomialCoefficient, Heads.polynomialCoefficientMeaning, Heads.polynomialDegree, Heads.polynomialDegreeMeaning,
    Heads.natValue?, one_polynomial, degree, leading, weight, HaveValuesSomewhereOffCuts, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    DefinedSomewhere, evalBodies, evalBodiesAsFunctions, eval, Defined, DefinedArguments, evalArguments, Expr.args, Function.update,
    assignmentWithIntegralValues, intValue?_eq_some_iff, $ts,*])

private theorem degree_source_complex :
    (CoverageReading.complex (degreeModel ℂ)).SourceAt rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten degreeSample 1 := by
  constructor
  · read_degree_complex []
    exact ⟨1, fun t => by read_degree_complex []⟩
  have hq : ∀ᶠ t : ℂ in 𝓝 1, 1+t+t^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun t : ℂ => 1+t+t^2) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  filter_upwards [hq] with t ht
  read_degree_complex [ht, Complex.slitPlane_ne_zero ht]

/-- `Pq = 1` and `p = -1/2` make `degree(Pq) + 2p + 1` zero at a regular source. -/
theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten .complex := by
  intro h
  have h' := holdsOnDomain_body_of_holdsForAllExponentsWithHeads h ⟨rfl, rfl⟩ degreeModel_admits_complex
  apply not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten) rfl ?_
    degreeSample 1 degree_source_complex.1 degree_source_complex.2 ?_ h'
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    rfl
  · intro Φ
    read_degree_complex []

/-- Division is valid across the written range, including the zero denominator and `x = 0`. -/
theorem rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionAsWritten.heads [rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision] .complex := by
  refine ⟨by simp, ?_, ⟨_, degreeSample, 1, degreeModel_admits_complex, degree_source_complex⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_02_01_06Rule005PolynomialTimesQuadraticPowerReductionByPolynomialDivision, by simp, h.1, h.2⟩

end OSR.Rubi
