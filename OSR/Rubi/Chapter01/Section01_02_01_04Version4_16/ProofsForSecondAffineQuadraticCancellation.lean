module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RaisingAtSharedQuadraticRoot

@[expose] public section

/-! # firstPower quadratic denominator sharing the second powered affine factor

Replace the quadratic by its polynomial quotient before shifting the
order of the affine factor. No power is split across two bases, and the
quotient has no zeros where the source denominator has a value. If the
second factor is stationary, pull out its unchanged principal power.
-/

namespace OSR.Toolkit.SecondAffineQuadraticCancellation

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev squareExpr (secondAffine : Expr) := Expr.pow secondAffine (z 2)
abbrev inv (secondAffine : Expr) := Expr.pow secondAffine (z (-1))
abbrev neg (secondAffine : Expr) := mul (z (-1)) secondAffine
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev f := v "f"
abbrev g := v "g"
abbrev n := v "n"
abbrev firstPower := Expr.pow (add (v "d") (mul (v "e") x)) (v "m")
abbrev secondAffine := add f (mul g x)
abbrev quadratic (full : Bool) := add (if full then add a (mul b x) else a) (mul c (squareExpr x))
abbrev cofactor (full : Bool) := add (mul (mul c g) x) (if full then add (mul b g) (neg (mul c f)) else neg (mul c f))
abbrev resultant (full : Bool) := add (if full then add (mul c (squareExpr f)) (neg (mul (mul b f) g)) else mul c (squareExpr f)) (mul a (squareExpr g))
abbrev source (full : Bool) := mul (mul firstPower (.pow secondAffine n)) (inv (quadratic full))
abbrev movingTests (full : Bool) := [Condition.ne g (z 0), .eq (resultant full) (z 0)]
abbrev movingResidual (full : Bool) := mul (mul firstPower (.pow secondAffine (add n (z (-1))))) (inv (cofactor full))
abbrev movingResult := mul (squareExpr g) (v "I1")
abbrev stationaryTests := [Condition.eq g (z 0)]
abbrev stationaryResidual (full : Bool) := mul firstPower (inv (quadratic full))
abbrev stationaryResult := mul (.pow f n) (v "I1")

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- A vanishing resultant replaces the denominator by its linear quotient. -/
theorem moving (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" (movingTests full) (source full) movingResult [("I1", movingResidual full)] := by
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t ht => ?_
  let ρ := Function.update env "x" t
  let b₀ := if full then env "b" else 0
  let Q₀ := env "a"+b₀*t+env "c"*t^2
  let B₀ := env "f"+env "g"*t
  let H₀ := env "c"*env "g"*t + (b₀*env "g"-env "c"*env "f")
  have hQ : exprValue I P ρ (quadratic full) = Q₀ := by
    cases full <;> simp [quadratic, v, z, x, a, b, c, add, mul, squareExpr, exprValue, Function.update, ρ, b₀, Q₀]
  have hH : exprValue I P ρ (cofactor full) = H₀ := by
    cases full <;> simp [cofactor, v, z, x, b, c, f, g, add, mul, neg, exprValue, Function.update, ρ, b₀, H₀, sub_eq_add_neg]
  have hB : exprValue I P ρ secondAffine = B₀ := by simp [secondAffine, add, mul, f, g, x, v, exprValue, ρ, B₀, Function.update]
  have hcd : env "g" ≠ 0 ∧ env "c"*env "f"^2 - b₀*env "f"*env "g"+env "a"*env "g"^2 = 0 := by
    cases full <;> simpa [movingTests, b₀, resultant, f, g, a, b, c, squareExpr, add, mul, neg, v, z, AllConditionsHold,
      ConditionHolds, TermIsDefined, exprValue, sub_eq_add_neg, mul_assoc] using hc
  have hq : TermIsDefined I P ρ (quadratic full) := by cases full <;> simp [quadratic, a, b, c, x, add, mul, squareExpr, v, z, TermIsDefined]
  have hh : TermIsDefined I P ρ (cofactor full) := by cases full <;> simp [cofactor, b, c, f, g, x, neg, add, mul, v, z, TermIsDefined]
  change (TermIsDefined I P ρ firstPower ∧ TermIsDefined I P ρ (.pow secondAffine n)) ∧
    TermIsDefined I P ρ (inv (quadratic full)) at ht
  have hp : P.powDefined B₀ (env "n") := by
    simpa [TermIsDefined, secondAffine, n, v, add, mul, f, g, x, Expr.closed, exprValue, ρ, B₀, Function.update] using ht.1.2
  have hq0 : Q₀ ≠ 0 := by
    cases full <;> simpa [inv, z, quadratic, TermIsDefined, hQ, hq, add, mul, squareExpr, a, b, c, v, x,
      exprValue, Function.update, ρ, Q₀, b₀] using ht.2
  have hsrc := And.intro (And.intro ht.1.1 hp) hq0
  have heq : env "g"^2*Q₀ = B₀*H₀ := by
    simpa [Q₀, B₀, H₀, RaisingAtSharedQuadraticRoot.quadraticValue,
      RaisingAtSharedQuadraticRoot.affineValue, RaisingAtSharedQuadraticRoot.secondFactorValue, add_comm] using
      RaisingAtSharedQuadraticRoot.common_root_factor hcd.2 t
  have hg2 := pow_ne_zero 2 hcd.1
  have hprod : B₀*H₀ ≠ 0 := heq ▸ mul_ne_zero hg2 hsrc.2
  have hs := L.shift 1 (-1) hsrc.1.2 (v := B₀) (e := env "n" + -1)
    (r := P.pow B₀ (env "n") * B₀⁻¹) rfl (by push_cast; ring) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · cases full <;> simpa [movingResidual, inv, mul, add, secondAffine, f, g, x, n, v, z,
      TermIsDefined, AllIntegrandsDefined, cofactor, neg, c, b, Expr.closed, Expr.varList, exprValue,
      ρ, B₀, H₀, b₀, Function.update, sub_eq_add_neg] using
      And.intro (And.intro hsrc.1.1 hs.1) (right_ne_zero_of_mul hprod)
  · simp [movingResult, squareExpr, mul, g, z, v, TermIsDefined]
  · have hv : env "g"^2 * (B₀⁻¹ * H₀⁻¹) = Q₀⁻¹ := by
      calc
        _ = env "g"^2 * (B₀*H₀)⁻¹ := by rw [mul_inv_rev, mul_comm B₀⁻¹ H₀⁻¹]
        _ = Q₀⁻¹ := by rw [← heq, mul_inv_rev]; field_simp [hcd.1]
    have hval : exprValue I P ρ (.pow secondAffine (add n (z (-1)))) = P.pow B₀ (env "n") * B₀⁻¹ := by
      simpa [exprValue, add, n, z, v, hB, ρ, Function.update] using hs.2
    change env "g" ^ (2 : ℤ) * ((exprValue I P ρ firstPower * exprValue I P ρ (.pow secondAffine (add n (z (-1))))) *
      exprValue I P ρ (cofactor full) ^ (-1 : ℤ)) =
      (exprValue I P ρ firstPower * P.pow (exprValue I P ρ secondAffine) (env "n")) * exprValue I P ρ (quadratic full) ^ (-1 : ℤ)
    rw [hval, hH, hQ, hB, zpow_ofNat, zpow_neg_one, zpow_neg_one, ← hv]
    ring

/-- Pull the original power of the stationary second factor outside. -/
theorem stationary (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" stationaryTests (source full) stationaryResult [("I1", stationaryResidual full)] := by
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t ht => ?_
  have hg : env "g" = 0 := by simpa [stationaryTests, g, v, z, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  let ρ := Function.update env "x" t
  change (TermIsDefined I P ρ firstPower ∧ TermIsDefined I P ρ (.pow secondAffine n)) ∧
    TermIsDefined I P ρ (inv (quadratic full)) at ht
  have hp : P.powDefined (env "f") (env "n") := by
    simpa [secondAffine, f, g, x, n, add, mul, v, Expr.closed, exprValue, TermIsDefined, ρ, Function.update, hg] using ht.1.2
  refine ⟨⟨⟨ht.1.1, ht.2⟩, trivial⟩, ?_, ?_⟩
  · simpa [stationaryResult, stationaryResidual, mul, f, n, v, TermIsDefined, Expr.closed,
      exprValue, assignmentWithIntegrals] using hp
  · simp [stationaryResult, stationaryResidual, source, stationaryTests, assignmentWithIntegrals, exprValue,
      mul, add, secondAffine, f, g, n, x, v, Function.update, hg, mul_left_comm]
    ring

end OSR.Toolkit.SecondAffineQuadraticCancellation

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.SecondAffineQuadraticCancellation

/-- Restore the written selectors without changing the literal conclusion. -/
def rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAsPrinted : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion with
    id := rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:59"
    conditions := [.ne (add (squareExpr b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0),
      .ne (add (add (mul c (squareExpr (v "d"))) (neg (mul (mul b (v "d")) (v "e")))) (mul a (squareExpr (v "e")))) (z 0),
      .nint (v "m"), .nint n, .gt (v "m") (z 0), .gt (z (-1)) n] }

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion with
    id := rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.id ++ "AtSharedSecondFactor"
    conditions := movingTests true
    result := movingResult
    integrals := [("I1", movingResidual true)] }

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor_holds_real :
    rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (moving InterpretationLaws.real true)

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor_holds_complex :
    rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving InterpretationLaws.complex true)

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion with
    id := rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.id ++ "AtStationarySecondFactor"
    conditions := stationaryTests
    result := stationaryResult
    integrals := [("I1", stationaryResidual true)] }

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor_holds_real :
    rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (stationary InterpretationLaws.real true)

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor_holds_complex :
    rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex true)

/-- Restore the written selectors without changing the literal conclusion. -/
def rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion with
    id := rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:60"
    conditions := [.ne (add (mul c (squareExpr (v "d"))) (mul a (squareExpr (v "e")))) (z 0),
      .nint (v "m"), .nint n, .gt (v "m") (z 0), .gt (z (-1)) n] }

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion with
    id := rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.id ++ "AtSharedSecondFactor"
    conditions := movingTests false
    result := movingResult
    integrals := [("I1", movingResidual false)] }

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor_holds_real :
    rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (moving InterpretationLaws.real false)

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor_holds_complex :
    rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving InterpretationLaws.complex false)

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion with
    id := rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.id ++ "AtStationarySecondFactor"
    conditions := stationaryTests
    result := stationaryResult
    integrals := [("I1", stationaryResidual false)] }

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor_holds_real :
    rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (stationary InterpretationLaws.real false)

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor_holds_complex :
    rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex false)

end OSR.Rubi
