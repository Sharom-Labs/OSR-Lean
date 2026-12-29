module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules013To016AndUnreleasedRules031To032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section

/-! When the quartic is a square, retain its local square-root branch as a constant factor and leave
only a rational integrand. This does not require a chart for the elliptic amplitude. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RepeatedQuartic

local notation "v" => Expr.var
local notation "mul" => Expr.app2 BinaryOperation.mul
local notation "add" => Expr.app2 BinaryOperation.add
local notation "inv" => fun z : Expr => Expr.pow z (Expr.int (-1))
local notation "x₂" => Expr.pow (v "x") (Expr.int 2)
local notation "x₄" => Expr.pow (v "x") (Expr.int 4)

abbrev quartic : Expr := add (add (v "a") (mul (v "b") x₂)) (mul (v "c") x₄)
abbrev lin : Expr := add (v "a") (mul (mul (v "b") (inv (.int 2))) x₂)
abbrev numerator : Expr := add (v "A") (mul (v "B") x₂)
abbrev denominator : Expr := add (v "d") (mul (v "e") x₂)
abbrev radical : Expr := .app2 .root quartic (Expr.int 2)
abbrev factor : Expr := mul lin (inv radical)
abbrev residual : Expr := mul numerator (inv (mul denominator lin))
abbrev source : Expr := mul numerator (inv (mul denominator radical))
abbrev conditions : List Condition :=
  [.eq (.pow (v "b") (.int 2)) (mul (mul (.int 4) (v "a")) (v "c")), .ne (v "a") (.int 0)]

private theorem factor_deriv {I : FieldInterpretation ℂ} {P : PowerExtension I}
    (L : InterpretationLaws I P) {a b c x : ℂ} (hΔ : b ^ 2 = 4 * a * c) (ha : a ≠ 0)
    (hr : I.rootDefined (a + b * x ^ 2 + c * x ^ 4) 2) (hq : a + b * x ^ 2 + c * x ^ 4 ≠ 0) :
    let U := fun x : ℂ => a + b * 2⁻¹ * x ^ 2
    let Q := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
    U x ≠ 0 ∧ HasDerivAt (fun x => U x * (I.root (Q x) 2)⁻¹) 0 x := by
  dsimp
  let U := fun x : ℂ => a + b * 2⁻¹ * x ^ 2
  let Q := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  change U x ≠ 0 ∧ HasDerivAt (fun x => U x * (I.root (Q x) 2)⁻¹) 0 x
  have hsq (z : ℂ) : U z ^ 2 = a * Q z := by
    dsimp [U, Q]
    linear_combination z ^ 4 / 4 * hΔ
  have hU : U x ≠ 0 := fun h => mul_ne_zero ha hq (by rw [← hsq, h]; simp)
  have du : HasDerivAt U (b * x) x := by
    have h := (((hasDerivAt_id' x).pow 2).const_mul (b * 2⁻¹)).const_add a
    convert h using 1
    push_cast
    ring
  have s : HasLogarithmicDerivativeAt U (b * x * (U x)⁻¹) x := .of_deriv du hU
  have hQ : HasLogarithmicDerivativeAt Q ((b * x * (U x)⁻¹) + (b * x * (U x)⁻¹)) x := by
    have h := (HasLogarithmicDerivativeAt.const (inv_ne_zero ha) x).mul (s.mul s)
    rw [zero_add] at h
    refine h.congr (.of_forall fun z => ?_)
    change Q z = a⁻¹ * (U z * U z)
    rw [← pow_two, hsq, inv_mul_cancel_left₀ ha]
  exact ⟨hU, (s.mul (hQ.root L hr).inv).hasDerivAt_zero (by ring)⟩

private theorem reduction (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" conditions source (mul factor (v "I1")) [("I1", residual)] := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc x hx => ?_
  have hF := hx.self_of_nhds
  simp [conditions, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] at hc
  simp [source, radical, numerator, denominator, quartic, TermIsDefined, exprValue] at hF
  obtain ⟨hroot, hden, hr0⟩ := hF
  have hq : env "a" + env "b" * x ^ 2 + env "c" * x ^ 4 ≠ 0 := by
    rw [← L.root_sq _ hroot]
    exact pow_ne_zero 2 hr0
  obtain ⟨hu, hderiv⟩ := factor_deriv L hc.1 hc.2 hroot hq
  simp [residual, factor, radical, lin, quartic, numerator, denominator, source, AllIntegrandsDefined,
    TermIsDefined, exprValue, hden, hu, hr0, hroot]
  refine ⟨hderiv, ?_⟩
  have cancel (u r n d : ℂ) (h : u ≠ 0) :
      u * r⁻¹ * (n * (u⁻¹ * d⁻¹)) = n * (r⁻¹ * d⁻¹) := by
    calc
      _ = (u * u⁻¹) * (n * (r⁻¹ * d⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h, one_mul]
  exact cancel _ _ _ _ hu

end RepeatedQuartic

/-- Reduce a perfect-square quartic to a rational integral with a locally constant branch factor. -/
def rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic : CalculusRule := { rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm with
  id := "integration.rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:13"
  shape := .antiderivRec
  result := .app2 .mul RepeatedQuartic.factor (.var "I1")
  integrals := [("I1", RepeatedQuartic.residual)]
  offCutReal := []
  offCutComplex := []
  conditions := RepeatedQuartic.conditions }

def rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.heads : List HeadSemantics := []

theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic_holds_complex :
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.heads .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  exact ⟨by simp [rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.heads, AllHeadsHaveMeaning], fun E _ => RepeatedQuartic.reduction E⟩

/-- Reduce a perfect-square quartic to a rational integral with a locally constant branch factor. -/
def rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic : CalculusRule := { rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm with
  id := "integration.rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:15"
  shape := .antiderivRec
  result := .app2 .mul RepeatedQuartic.factor (.var "I1")
  integrals := [("I1", RepeatedQuartic.residual)]
  offCutReal := []
  offCutComplex := []
  conditions := RepeatedQuartic.conditions }

def rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.heads : List HeadSemantics := []

theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic_holds_complex :
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.heads .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  exact ⟨by simp [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.heads, AllHeadsHaveMeaning], fun E _ => RepeatedQuartic.reduction E⟩

/-- The repeated quartic with a pole factor that differs between the two source examples. -/
def repeatedQuarticExample (neg : Bool) : String → ℂ
  | "A" | "B" | "a" | "c" => 1
  | "b" => -2
  | "d" => if neg then 3 else 2
  | "e" => if neg then -1 else 1
  | _ => 0

/-- The outer point `x = 2` is on the source even where the written elliptic amplitude fails. -/
theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic_instance_complex :
    (∀ c ∈ rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex (repeatedQuarticExample false) c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update (repeatedQuarticExample false) "x" 2) rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.body := by
  norm_num [rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic, rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, RepeatedQuartic.conditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    repeatedQuarticExample, Function.update, Expr.closed, PowerExtension.complex, intValue?_eq_some_iff, Complex.cpow_two,
    Complex.mem_slitPlane_iff, Complex.cpow_natCast, ComplexFunctions.sqrt, Complex.cpow_ne_zero_iff]

/-- The outer point `x = 2` is on the source even where the written elliptic amplitude fails. -/
theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic_instance_complex :
    (∀ c ∈ rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex (repeatedQuarticExample true) c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update (repeatedQuarticExample true) "x" 2) rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic.body := by
  norm_num [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtRepeatedQuartic, rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm, RepeatedQuartic.conditions,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    repeatedQuarticExample, Function.update, Expr.closed, PowerExtension.complex, intValue?_eq_some_iff, Complex.cpow_two,
    Complex.mem_slitPlane_iff, Complex.cpow_natCast, ComplexFunctions.sqrt, Complex.cpow_ne_zero_iff]

end OSR.Rubi
