module

public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules003To028
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.FractionalPower.WithExt
import OSR.Toolkit.PolynomialHead

@[expose] public section
noncomputable section

/-! # The weighted polynomial sum at a resonant index

The written positive-order and odd-exponent tests do not constrain the
outer exponent `m`. With `m = -4`, `n = 3`, `p = 1`, and constant
weight one, the first summand divides by zero on a regular source chart.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting OSR.Heads Filter Topology

/-- Keep the release order test rather than assuming the divisor is nonzero. -/
def rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests : CalculusRule :=
  {rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction with
    id := "integration.rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m:10"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .int (.app2 .mul (.app2 .sub (.var "n") (.int 1)) (.pow (.int 2) (.int (-1)))),
      .gt (.var "n") (.int 1), .gt (.var "p") (.int 0)] }

def rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests.heads : List HeadSemantics :=
  rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads

private noncomputable def constantPolynomialHeads (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] : HeadInterpretation 𝕜 :=
  { HeadInterpretation.ofList [(isPolynomial.sym, isPolynomialMeaning),
      (polynomialCoefficient.sym, polynomialCoefficientMeaning),
      (polynomialDegree.sym, polynomialDegreeMeaning), (finiteSum.sym, finiteSumMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem constant_polynomial_at_one {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] :
    polynomialOfFunction (fun _ : 𝕜 => 1) = 1 := polynomialOfFunction_eq (fun _ => by simp)

private theorem sumRange_cast_zero {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] :
    sumRange (0 : 𝕜) 0 = {0} := by
  simpa using (sumRange_cast (α := 𝕜) 0 0).trans (Finset.Icc_self _)

private theorem degree_zero {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] :
    ((polynomialOfFunction (fun _ : 𝕜 => 1)).natDegree : 𝕜) = 0 := by
  simp [constant_polynomial_at_one]

/-- Unit coefficients and `Pq = 1`, `n = 3`, `p = 1`, `m = -4`, `x = 1` annul the first divisor. -/
theorem rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests_not_holds_real :
    ¬ rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests.heads .real := by
  let r := rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests
  let env : String → ℝ := fun k => if k = "m" then -4 else if k = "n" then 3 else 1
  intro h
  have hm := h.2 (constantPolynomialHeads ℝ) (by
    simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests.heads, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads, HeadInterpretation.Admits,
      HeadInterpretation.GivesMeaning, constantPolynomialHeads, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
      isPolynomialMeaning, polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, polynomialCoefficientMeaning, finiteSum, finiteSumMeaning])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hm
  · intro i hi
    simp [r, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, constantPolynomialHeads, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff,
      finiteSum, finiteSumMeaning, sumRange_cast_zero, polynomialCoefficientMeaning, ratValue?_cast]
    exact isPolynomialFunction_one (fun _ => trivial)
  · filter_upwards [real_bases_near_one 3] with x ⟨hx, hQ, _⟩
    real_defined [r, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, constantPolynomialHeads, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff, hQ, hx, real_powDefined_iff, zpow_ofNat, pow_one]
  · intro Φ hd
    have bad := hd.1.2
    real_defined [r, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, constantPolynomialHeads, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff,
      finiteSum, finiteSumMeaning, sumRange_cast_zero, polynomialCoefficientMeaning, ratValue?_cast] at bad

/-- Unit coefficients and `Pq = 1`, `n = 3`, `p = 1`, `m = -4`, `x = 1` annul the first divisor. -/
theorem rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests_not_holds_complex :
    ¬ rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests.heads .complex := by
  let r := rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests
  let env : String → ℂ := fun k => if k = "m" then -4 else if k = "n" then 3 else 1
  intro h
  have hm := h.2 (constantPolynomialHeads ℂ) (by
    simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests.heads, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction.heads, HeadInterpretation.Admits,
      HeadInterpretation.GivesMeaning, constantPolynomialHeads, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
      isPolynomialMeaning, polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, polynomialCoefficientMeaning, finiteSum, finiteSumMeaning])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hm.2.2
  · intro i hi
    simp [r, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, constantPolynomialHeads, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff,
      finiteSum, finiteSumMeaning, sumRange_cast_zero, polynomialCoefficientMeaning, ratValue?_cast]
    exact isPolynomialFunction_one fun _ => trivial
  · filter_upwards [complex_bases_near_one 3] with x ⟨hx, hQ, _⟩
    complex_defined [r, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, constantPolynomialHeads, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff, hQ, hx, real_powDefined_iff, zpow_ofNat, pow_one]
  · intro Φ hd
    suffices ¬ HasValueOffCuts _ _ PrincipalDomain.complex r.varyingVariables
        (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x 1) r.result from this hd
    complex_defined [r, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, constantPolynomialHeads, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, degree_zero, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff,
      finiteSum, finiteSumMeaning, sumRange_cast_zero, polynomialCoefficientMeaning, ratValue?_cast]

/-- This split has no summand denominators. -/
def rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests (.right (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m"))
    (.fn "Pq" (.args [(.var "x")]))) .factor) "a" "b" (.pow (.var "x") (.var "n")) (.var "p")

def rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads : List HeadSemantics := [isPolynomial]

theorem rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting_holds_real :
    rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads .real :=
    ⟨by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads, AllHeadsHaveMeaning, isPolynomial], fun E _ =>
      splitOrder_reduction (PowerDerivativeLaws.realWithHeads E) rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests _ "a" "b" _ _ rfl rfl rfl rfl⟩

theorem rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads .complex :=
  .of_off_all_cuts (by decide) <|
    ⟨by simp [rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads, AllHeadsHaveMeaning, isPolynomial], fun E _ =>
      splitOrder_reduction (PowerDerivativeLaws.complexWithHeads E) rubi01_01_03_08Rule010XPowerTimesPolynomialTimesBinomialPowerReductionOnWrittenTests _ "a" "b" _ _ rfl rfl rfl rfl⟩

end OSR.Rubi
