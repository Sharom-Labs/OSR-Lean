module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsForDegenerateQuadraticDenominators
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules082To083OfXPowerAndQuadraticBinomialByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer -- shake: keep

@[expose] public section

/-! # A quadratic divisor shared by a quartic in the variable `x²`

Use polynomial division before changing any powers. When the resultant
is zero, only one integral remains. Its order shift is at the original
quartic base, so no product-of-principal-powers identity is needed.
-/

namespace OSR.Toolkit.SharedQuarticDenominator

open OSR.Calculus OSR.FractionalPower
open OSR.Toolkit.QuadraticDenominatorDegeneracies (x d e xSquared den source)

abbrev z := Expr.int
abbrev v := Expr.var
abbrev add := Expr.app2 BinaryOperation.add
abbrev mul := Expr.app2 BinaryOperation.mul
abbrev sq (A : Expr) := Expr.pow A (z 2)
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev p := v "p"
abbrev q (full : Bool) : Expr :=
  add (if full then add a (mul b xSquared) else a) (mul c (.pow x (z 4)))
abbrev resultant (full : Bool) : Expr :=
  add (if full then add (mul c (sq d)) (mul (mul (mul (z (-1)) b) d) e) else mul c (sq d)) (mul a (sq e))
abbrev quotient (full : Bool) : Expr :=
  add (mul (mul c e) xSquared) (if full then add (mul b e) (mul (mul (z (-1)) c) d) else mul (mul (z (-1)) c) d)
abbrev tests (full : Bool) : List Condition := [.ne e (z 0), .eq (resultant full) (z 0)]
abbrev closedCoefficient : Expr := .pow (sq e) (z (-1))
abbrev result : Expr := mul closedCoefficient (v "I1")
abbrev residual (N : Expr) (full : Bool) : Expr :=
  mul (mul N (.pow (q full) (add p (z (-1))))) (quotient full)
abbrev input (N : Expr) (full : Bool) : Expr := source (mul N (.pow (q full) p))
abbrev scale : Expr := .pow (mul (v "f") x) (v "m")

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- This polynomial identity is valid even when the leading coefficient vanishes. -/
theorem division (a b c d e y : K) :
    e^2 * (a + b*y + c*y^2) = (d+e*y)*(c*e*y + (b*e - c*d)) + (c*d^2 - b*d*e + a*e^2) := by
  ring

/-- Replace the quadratic denominator by its polynomial quotient at a common root. -/
theorem holds (L : InterpretationLaws I P) (N : Expr) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" (tests full) (input N full) result [("I1", residual N full)] := by
  refine L.reductionHolds_of_linear_combination (by
    change isLinearInIntegrals "x" ["I1"] result = true
    decide) fun env hc t hF => ?_
  let ρ := Function.update env "x" t
  let B := if full then env "b" else 0
  let Q := env "a" + B * t^2 + env "c" * t^4
  let D := env "d" + env "e" * t^2
  let H := env "c" * env "e" * t^2 + (B * env "e" - env "c" * env "d")
  have hQ : exprValue I P ρ (q full) = Q := by
    cases full <;> simp [q, B, Q, xSquared, x, add, mul, v, a, b, c, z, exprValue, ρ, Function.update]
  have hD : exprValue I P ρ den = D := by
    simp [den, StationaryDenominator.mul, xSquared, d, e, x, exprValue, ρ, D, Function.update]
  have hH : exprValue I P ρ (quotient full) = H := by
    cases full <;> simp [quotient, B, H, d, e, xSquared, x, add, mul, v, a, b, c, z, exprValue, ρ, Function.update, sub_eq_add_neg]
  have htcs : env "e" ≠ 0 ∧ env "c" * env "d"^2 - B * env "d" * env "e" + env "a" * env "e"^2 = 0 := by
    cases full <;> simpa [tests, B, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
      resultant, add, mul, sq, d, e, a, b, c, z, sub_eq_add_neg] using hc
  have hqdef : TermIsDefined I P ρ (q full) := by
    cases full <;> simp [q, add, mul, a, b, c, xSquared, x, z, TermIsDefined]
  have hHdef : TermIsDefined I P ρ (quotient full) := by
    cases full <;> simp [quotient, d, e, b, c, add, mul, xSquared, x, z, TermIsDefined]
  have ht : (TermIsDefined I P ρ N ∧ P.powDefined Q (env "p")) ∧ D ≠ 0 := by
    cases full <;> simpa [input, source, StationaryDenominator.mul, StationaryDenominator.inv,
      den, d, e, xSquared, x, mul, p, v, TermIsDefined, Expr.closed, exprValue,
      q, a, b, c, z, add, B, Q, ρ, D, Function.update] using hF
  have hshift := L.shift (v := Q) (e := env "p" + -1)
    (r := P.pow Q (env "p") * Q⁻¹) 1 (-1) ht.1.2 rfl (by push_cast; ring) (by simp)
  have hid : env "e" ^ 2 * Q = D * H := by
    have h := division (env "a") B (env "c") (env "d") (env "e") (t^2)
    rw [htcs.2, add_zero] at h
    convert h using 1 <;> dsimp only [Q, D, H] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · cases full <;> simpa [residual, AllIntegrandsDefined, TermIsDefined, mul, add, z, p, v, Expr.closed,
      q, quotient, a, b, c, d, e, x, xSquared, B, Q, exprValue, ρ, Function.update] using
      And.intro ht.1.1 hshift.1
  · simp [result, closedCoefficient, mul, sq, e, z, TermIsDefined, assignmentWithIntegrals,
      exprValue, htcs.1]
  · have he2 := pow_ne_zero 2 htcs.1
    have hn := L.pow.ne_zero _ _ ht.1.2
    have hH0 : H ≠ 0 := right_ne_zero_of_mul (hid ▸ mul_ne_zero he2 hn)
    have hcoeff : (env "e" ^ 2)⁻¹ * Q⁻¹ * H = D⁻¹ := calc
      _ = (env "e" ^ 2 * Q)⁻¹ * H := by rw [mul_inv_rev]; ring
      _ = D⁻¹ * (H⁻¹ * H) := by rw [hid, mul_inv_rev]; ring
      _ = _ := by simp [hH0]
    have hvalue : (env "e" ^ 2)⁻¹ * (exprValue I P ρ N *
        P.pow Q (env "p" + -1) * H) = (exprValue I P ρ N * P.pow Q (env "p")) * D⁻¹ := by
      rw [hshift.2, ← hcoeff]
      ring
    cases full <;> simpa [input, source, StationaryDenominator.mul, StationaryDenominator.inv,
      result, closedCoefficient, residual, assignmentWithIntegrals, sq, z, e, p, v, add, mul,
      q, quotient, den, xSquared, x, a, b, c, d, B, Q, D, H,
      exprValue, ρ, Function.update, sub_eq_add_neg, List.lookup, List.head!] using hvalue

end OSR.Toolkit.SharedQuarticDenominator

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.SharedQuarticDenominator

/-- Keep all written selectors, without shape-matching coefficient assumptions. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion "AsPrinted"
    [.ne (add (sq b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0), .gt (z (-1)) p, .gt (v "m") (z 0)] with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:83" }

/-- Keep the original independence ordering as well as the original result. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant : CalculusRule :=
  { rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "WithWrittenTestsAndResultant"
    conditions := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions }

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant_holds_real :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant_holds_complex :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor : CalculusRule :=
  { rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AtSharedQuadraticFactor"
    conditions := tests true
    result := result
    integrals := [("I1", residual scale true)] }

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_real :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (holds InterpretationLaws.real scale true)

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_complex :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (holds InterpretationLaws.complex scale true)

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor : CalculusRule :=
  { rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AtConstantQuadraticDivisor"
    conditions := QuadraticDenominatorDegeneracies.guards false
    result := QuadraticDenominatorDegeneracies.result false
    integrals := QuadraticDenominatorDegeneracies.residuals false (mul scale (.pow (q true) p)) }

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_real :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (QuadraticDenominatorDegeneracies.holds InterpretationLaws.real false (mul scale (.pow (q true) p)))

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_complex :
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (QuadraticDenominatorDegeneracies.holds InterpretationLaws.complex false (mul scale (.pow (q true) p)))

/-- Keep all written selectors, without shape-matching coefficient assumptions. -/
def rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion "AsPrinted"
    [.gt (z (-1)) p, .gt (v "m") (z 0)] with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:84" }

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor : CalculusRule :=
  { rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "AtSharedQuadraticFactor"
    conditions := tests false
    result := result
    integrals := [("I1", residual scale false)] }

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_real :
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (holds InterpretationLaws.real scale false)

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_complex :
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (holds InterpretationLaws.complex scale false)

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor : CalculusRule :=
  { rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "AtConstantQuadraticDivisor"
    conditions := QuadraticDenominatorDegeneracies.guards false
    result := QuadraticDenominatorDegeneracies.result false
    integrals := QuadraticDenominatorDegeneracies.residuals false (mul scale (.pow (q false) p)) }

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_real :
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (QuadraticDenominatorDegeneracies.holds InterpretationLaws.real false (mul scale (.pow (q false) p)))

theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_complex :
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (QuadraticDenominatorDegeneracies.holds InterpretationLaws.complex false (mul scale (.pow (q false) p)))

end OSR.Rubi
