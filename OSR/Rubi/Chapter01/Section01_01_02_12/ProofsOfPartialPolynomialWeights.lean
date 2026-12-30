module

public import OSR.Rubi.Chapter01.Section01_01_02_12.StatedRule011
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.FractionalPower.WithExt
import OSR.Toolkit.PolynomialQuadraticOrderSplitting

@[expose] public section
noncomputable section

/-! # Partial coefficients in a polynomial-weighted quadratic reduction -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.BinomialOrderSplitting

/-- Keep the release selectors without assuming the translated coefficients have values. -/
def rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m:11"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.fn "f" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "p")]))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.var "m")))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .add (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "p")])) (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "p")])) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "p")]))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.var "m")))))))]
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .int (.var "m"),
      .gt (.int 0) (.var "m"),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

def rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted.heads : List HeadSemantics := [Heads.isPolynomial]

/-- At one, take `Pq = 1`, `m = -1`, `p = -2`, and unit coefficients.
The source is regular but the translated auxiliary coefficients are undefined. -/
theorem rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "m" then -1 else if k = "p" then -2 else 1
  intro h
  have hmodel := h.2 (polynomialWeightOne ℝ) polynomialWeightOne_admits_real
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hmodel
  · intro i hi
    simp [r, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, env, polynomialWeightOne, polynomialsEqualOne, functionsEqualOne, intValue?_eq_some_iff, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers]
    exact isPolynomialFunction_one fun _ => trivial
  · filter_upwards [real_bases_near_one 1, real_bases_near_one 2] with x ⟨hx, hA, _⟩ ⟨_, hQ, _⟩
    simp only [pow_one] at hA
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, env, polynomialWeightOne, polynomialsEqualOne, functionsEqualOne, Function.update, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, hx, hA, hQ, hx.ne', hA.ne', hQ.ne']
  · intro Φ
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, env, polynomialWeightOne, polynomialsEqualOne, functionsEqualOne]

/-- At one, take `Pq = 1`, `m = -1`, `p = -2`, and unit coefficients.
The source is regular but the translated auxiliary coefficients are undefined. -/
theorem rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "m" then -1 else if k = "p" then -2 else 1
  intro h
  have hmodel := h.2 (polynomialWeightOne ℂ) polynomialWeightOne_admits_complex
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hmodel.2.2
  · intro i hi
    simp [r, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, env, polynomialWeightOne, polynomialsEqualOne, functionsEqualOne, intValue?_eq_some_iff, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesAsFunctionsWithPowers]
    exact isPolynomialFunction_one fun _ => ⟨⟨trivial, trivial⟩, rfl⟩
  · filter_upwards [complex_bases_near_one 1, complex_bases_near_one 2] with x ⟨hx, hA, _⟩ ⟨_, hQ, _⟩
    simp only [pow_one] at hA
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, env, polynomialWeightOne, polynomialsEqualOne, functionsEqualOne, Function.update, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesAsFunctionsWithPowers, hx, hA, hQ, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReduction, env, polynomialWeightOne, polynomialsEqualOne, functionsEqualOne]

/-- The order split keeps the polynomial weight and needs no auxiliary coefficient. -/
def rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted
    (.right (.app2 .mul (.pow (binomial "d" "e" (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) .factor) "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := [Heads.isPolynomial]

theorem rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .real :=
  ⟨by simp [rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads, AllHeadsHaveMeaning, Heads.isPolynomial], fun E _ =>
      splitOrder_holds_for_quadratic_with_weight (PowerDerivativeLaws.realWithHeads E) rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted _ rfl⟩

theorem rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .complex :=
  .of_off_all_cuts (by decide) <|
    ⟨by simp [rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads, AllHeadsHaveMeaning, Heads.isPolynomial], fun E _ =>
      splitOrder_holds_for_quadratic_with_weight (PowerDerivativeLaws.complexWithHeads E) rubi01_01_02_12Rule011LinearPowerTimesPolynomialTimesQuadraticBinomialPowerReductionAsPrinted _ rfl⟩

end OSR.Rubi
