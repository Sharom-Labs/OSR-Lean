module

public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules005To047
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # The written finite sum with zero polynomial weight

The positive written orders protect the divisors for every index of
a nonzero polynomial. The OSR translation of `Expon` has no value on
the zero polynomial; the order split does not need its degree.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting OSR.Heads Filter Topology

private noncomputable def constantPolynomialHeads (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] : HeadInterpretation 𝕜 :=
  { HeadInterpretation.ofList [(isPolynomial.sym, isPolynomialMeaning),
      (polynomialCoefficient.sym, polynomialCoefficientMeaning),
      (polynomialDegree.sym, polynomialDegreeMeaning), (finiteSum.sym, finiteSumMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem sumRange_cast_zero {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] :
    sumRange (0 : 𝕜) 0 = {0} := by
  simpa using (sumRange_cast (α := 𝕜) 0 0).trans (Finset.Icc_self _)

/-- Keep the release order test rather than assuming the divisor is nonzero. -/
def rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests : CalculusRule :=
  {rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction with
    id := "integration.rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m:5"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .int (.app2 .mul (.app2 .sub (.var "n") (.int 1)) (.pow (.int 2) (.int (-1)))),
      .gt (.var "n") (.int 1), .gt (.var "p") (.int 0)] }

def rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests.heads : List HeadSemantics :=
  rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads

private noncomputable def zeroPolynomialHeads (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] : HeadInterpretation 𝕜 :=
  { constantPolynomialHeads 𝕜 with fn := fun _ _ => 0 }

private theorem zero_polynomial {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] :
    polynomialOfFunction (fun _ : 𝕜 => 0) = 0 := polynomialOfFunction_eq fun _ => by simp

private theorem zero_is_polynomial {𝕜 : Type} [Field 𝕜] {dom : 𝕜 → Prop} (h : ∀ v, dom v) :
    IsPolynomialFunction (⟨fun _ : 𝕜 => 0, dom⟩ : PartialFunction 𝕜) :=
  ⟨0, fun v => ⟨h v, by simp⟩⟩

/-- With `Pq = 0`, the source is defined but the translated degree bound has no value. -/
theorem rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests_not_holds_real :
    ¬ rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests.heads .real := by
  let r := rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests
  let env : String → ℝ := fun k => if k = "n" then 3 else 1
  intro h
  have hm := h.2 (zeroPolynomialHeads ℝ) (by
    simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests.heads, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads, HeadInterpretation.Admits,
      HeadInterpretation.GivesMeaning, zeroPolynomialHeads, constantPolynomialHeads, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
      isPolynomialMeaning, polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, polynomialCoefficientMeaning, finiteSum, finiteSumMeaning])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hm
  · intro i hi
    simp [r, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, zeroPolynomialHeads, constantPolynomialHeads, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, zero_polynomial, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff,
      finiteSum, finiteSumMeaning, sumRange_cast_zero, polynomialCoefficientMeaning, ratValue?_cast]
    exact zero_is_polynomial (fun _ => trivial)
  · filter_upwards [real_bases_near_one 3] with x ⟨hx, hQ, _⟩
    real_defined [r, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, zeroPolynomialHeads, constantPolynomialHeads, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, zero_polynomial, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff, hQ, hx, real_powDefined_iff, zpow_ofNat, pow_one]
  · intro Φ hd
    have bad := hd.1.2
    real_defined [r, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, zeroPolynomialHeads, constantPolynomialHeads, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, zero_polynomial, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff,
      finiteSum, finiteSumMeaning, sumRange_cast_zero, polynomialCoefficientMeaning, ratValue?_cast] at bad

/-- With `Pq = 0`, the source is defined but the translated degree bound has no value. -/
theorem rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests_not_holds_complex :
    ¬ rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests.heads .complex := by
  let r := rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests
  let env : String → ℂ := fun k => if k = "n" then 3 else 1
  intro h
  have hm := h.2 (zeroPolynomialHeads ℂ) (by
    simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests.heads, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction.heads, HeadInterpretation.Admits,
      HeadInterpretation.GivesMeaning, zeroPolynomialHeads, constantPolynomialHeads, HeadInterpretation.ofList, lookupMeaning, isPolynomial,
      isPolynomialMeaning, polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, polynomialCoefficientMeaning, finiteSum, finiteSumMeaning])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hm.2.2
  · intro i hi
    simp [r, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, zeroPolynomialHeads, constantPolynomialHeads, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, zero_polynomial, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff,
      finiteSum, finiteSumMeaning, sumRange_cast_zero, polynomialCoefficientMeaning, ratValue?_cast]
    exact zero_is_polynomial fun _ => trivial
  · filter_upwards [complex_bases_near_one 3] with x ⟨hx, hQ, _⟩
    complex_defined [r, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, zeroPolynomialHeads, constantPolynomialHeads, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, zero_polynomial, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff, hQ, hx, real_powDefined_iff, zpow_ofNat, pow_one]
  · intro Φ hd
    suffices ¬ HasValueOffCuts _ _ PrincipalDomain.complex r.varyingVariables
        (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x 1) r.result from this hd
    complex_defined [r, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests, rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReduction, env, Function.update, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, zeroPolynomialHeads, constantPolynomialHeads, ArgumentsHaveValuesOffCuts, evalBodiesOffCuts, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, evalArguments, eval,
      HeadInterpretation.ofList, lookupMeaning, isPolynomial, isPolynomialMeaning,
      polynomialDegree, polynomialDegreeMeaning, polynomialCoefficient, zero_polynomial, DefinedSomewhere, DefinedArguments, Defined, intValue?_eq_some_iff,
      finiteSum, finiteSumMeaning, sumRange_cast_zero, polynomialCoefficientMeaning, ratValue?_cast]

/-- This split has no summand denominators. -/
def rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests (.right (.fn "Pq" (.args [(.var "x")])) .factor) "a" "b" (.pow (.var "x") (.var "n")) (.var "p")

def rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads : List HeadSemantics := [isPolynomial]

theorem rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting_holds_real :
    rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads .real :=
    ⟨by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads, AllHeadsHaveMeaning, isPolynomial], fun E _ =>
      splitOrder_reduction (PowerDerivativeLaws.realWithHeads E) rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests _ "a" "b" _ _ rfl rfl rfl rfl⟩

theorem rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads .complex :=
  .of_off_all_cuts (by decide) <|
    ⟨by simp [rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTestsByBinomialOrderSplitting.heads, AllHeadsHaveMeaning, isPolynomial], fun E _ =>
      splitOrder_reduction (PowerDerivativeLaws.complexWithHeads E) rubi01_01_03_07Rule005PolynomialTimesBinomialPowerReductionOnWrittenTests _ "a" "b" _ _ rfl rfl rfl rfl⟩

end OSR.Rubi
