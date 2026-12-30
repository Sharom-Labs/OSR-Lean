module

public import OSR.Rubi.Chapter01.Section01_01_02_10.StatedRules001To006
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.FractionalPower.WithExt
import OSR.Toolkit.PolynomialQuadraticOrderSplitting

@[expose] public section
noncomputable section

/-! # The leading-degree recurrence at a zero divisor

For the constant polynomial the written scalar divisor is `b (2p+1)`.
The release test permits `p = -1/2`; at that order the source has a
regular point but the literal result divides by zero. Splitting the
binomial power needs no division by this constant.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting OSR.Heads Filter Topology

/-- Keep the release order test rather than assuming the divisor is nonzero. -/
def rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest : CalculusRule :=
  {rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction with
    id := "integration.rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.10 P(x) (a+b x^2)^p.m:6"
    excluded := []
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .ne (.var "b") (.int 0), .gt (.var "p") (.int (-1))] }

def rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest.heads : List HeadSemantics :=
  rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction.heads

private noncomputable def constantPolynomialHeads (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] : HeadInterpretation 𝕜 :=
  { HeadInterpretation.ofList [(isPolynomial.sym, isPolynomialMeaning),
      (polynomialCoefficient.sym, polynomialCoefficientMeaning),
      (polynomialDegree.sym, polynomialDegreeMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem constant_polynomial_at_one {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] :
    polynomialOfFunction (fun _ : 𝕜 => 1) = 1 := polynomialOfFunction_eq (fun _ => by simp)

private theorem degree_zero {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] :
    ((polynomialOfFunction (fun _ : 𝕜 => 1)).natDegree : 𝕜) = 0 := by
  simp [constant_polynomial_at_one]

/-- Unit coefficients and `Pq = 1`, `p = -1/2`, `x = 1` meet the written test but annul the divisor. -/
theorem rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest_not_holds_real :
    ¬ rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest.HoldsForAllExponentsWithHeads rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest.heads .real := by
  let r := rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest
  let env : String → ℝ := fun k => if k = "p" then -(1 / 2) else 1
  intro h
  have hm := h.2 (constantPolynomialHeads ℝ) (by
    simp [rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest.heads, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction.heads, HeadInterpretation.Admits,
      HeadInterpretation.GivesMeaning, constantPolynomialHeads, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
      isPolynomialMeaning, polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, polynomialCoefficientMeaning])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hm
  · intro i hi
    simp [r, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, constantPolynomialHeads, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff]
    exact isPolynomialFunction_one (fun _ => trivial)
  · filter_upwards [real_bases_near_one 2] with x ⟨_, hQ, _⟩
    real_defined [r, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, constantPolynomialHeads, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff, hQ]
  · intro Φ hd
    have bad := hd.1.2
    real_defined [r, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, constantPolynomialHeads, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff] at bad

/-- Unit coefficients and `Pq = 1`, `p = -1/2`, `x = 1` meet the written test but annul the divisor. -/
theorem rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest_not_holds_complex :
    ¬ rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest.HoldsForAllExponentsWithHeads rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest.heads .complex := by
  let r := rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest
  let env : String → ℂ := fun k => if k = "p" then -(1 / 2) else 1
  intro h
  have hm := h.2 (constantPolynomialHeads ℂ) (by
    simp [rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest.heads, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction.heads, HeadInterpretation.Admits,
      HeadInterpretation.GivesMeaning, constantPolynomialHeads, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
      isPolynomialMeaning, polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, polynomialCoefficientMeaning])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hm.2.2
  · intro i hi
    simp [r, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, constantPolynomialHeads, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff]
    exact isPolynomialFunction_one fun _ => trivial
  · filter_upwards [complex_bases_near_one 2] with x ⟨_, hQ, _⟩
    complex_defined [r, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, constantPolynomialHeads, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff, hQ]
  · intro Φ hd
    suffices ¬ HasValueOffCuts _ _ PrincipalDomain.complex r.varyingVariables
        (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x 1) r.result from this hd
    complex_defined [r, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest, rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, constantPolynomialHeads, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff]

/-- A power-order split preserves the polynomial on the full written source chart. -/
def rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest (.right (.fn "Pq" (.args [(.var "x")])) .factor)
    "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting.heads : List HeadSemantics := [isPolynomial]

theorem rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting_holds_real :
    rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting.heads .real :=
  ⟨by simp [rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting.heads, AllHeadsHaveMeaning, isPolynomial], fun E _ =>

      splitOrder_holds_for_quadratic_with_weight (PowerDerivativeLaws.realWithHeads E) rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest _ rfl⟩

theorem rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting.heads .complex :=
  .of_off_all_cuts (by decide) <|
    ⟨by simp [rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTestByBinomialOrderSplitting.heads, AllHeadsHaveMeaning, isPolynomial], fun E _ =>
      splitOrder_holds_for_quadratic_with_weight (PowerDerivativeLaws.complexWithHeads E) rubi01_01_02_10Rule006PolynomialTimesQuadraticBinomialPowerReductionOnWrittenTest _ rfl⟩

end OSR.Rubi
