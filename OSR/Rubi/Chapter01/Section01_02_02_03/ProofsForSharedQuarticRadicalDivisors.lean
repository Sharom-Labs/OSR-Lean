module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Raise the quadratic order at a shared quartic root

For a quartic written as a quadratic in `x²`, clear the denominator
of its polynomial division by `d+e*x²`. If the remainder is zero,
raising the order of the quadratic by one is compensated by the
quotient over the original radicand. This leaves the principal square
root at its original base. A zero slope instead permits extraction
of the original constant power.
-/

namespace OSR.Toolkit.QuarticRadicalSharedFactor

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev squareExpr (binomialExpr : Expr) := Expr.pow binomialExpr (z 2)
abbrev inv (binomialExpr : Expr) := Expr.pow binomialExpr (z (-1))
abbrev neg (binomialExpr : Expr) := mul (z (-1)) binomialExpr
abbrev root (binomialExpr : Expr) := Expr.app2 .root binomialExpr (z 2)
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev q := v "q"
abbrev x₂ := squareExpr x
abbrev binomialExpr := add d (mul e x₂)
abbrev quarticExpr (full : Bool) := add (if full then add a (mul b x₂) else a) (mul c (.pow x (z 4)))
abbrev quotientExpr (full : Bool) := add (mul (mul c e) x₂) (if full then add (mul b e) (neg (mul c d)) else neg (mul c d))
abbrev resultantExpr (full : Bool) := add (if full then add (mul c (squareExpr d)) (neg (mul (mul b d) e)) else mul c (squareExpr d)) (mul a (squareExpr e))
abbrev source (full : Bool) := mul (.pow binomialExpr q) (inv (root (quarticExpr full)))
abbrev raised := Expr.pow binomialExpr (add q (z 1))
abbrev sharedTests (full : Bool) := [Condition.ne e (z 0), .eq (resultantExpr full) (z 0)]
abbrev sharedResidual (full : Bool) := mul (mul raised (inv (root (quarticExpr full)))) (mul (quotientExpr full) (inv (quarticExpr full)))
abbrev sharedResult := mul (inv (squareExpr e)) (v "I1")
abbrev stationaryTests := [Condition.eq e (z 0)]
abbrev stationaryResult := mul (.pow d q) (v "I1")
abbrev stationaryResidual (full : Bool) := inv (root (quarticExpr full))

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- Cleared polynomial division in the variable `y=x²`. -/
theorem division (a b c d e y : K) :
    e^2*(a+b*y+c*y^2) = (d+e*y)*(c*e*y+(b*e-c*d)) + (c*d^2-b*d*e+a*e^2) := by ring

/-- The shared-factor chart adds neither a power branch nor a source pole. -/
theorem shared (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" (sharedTests full) (source full) sharedResult [("I1", sharedResidual full)] := by
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t ht => ?_
  let ρ := Function.update env "x" t
  let b₀ := if full then env "b" else 0
  let A₀ := env "d"+env "e"*t^2
  let Q₀ := env "a"+b₀*t^2+env "c"*t^4
  let H₀ := env "c"*env "e"*t^2+(b₀*env "e"-env "c"*env "d")
  have hA : exprValue I P ρ binomialExpr = A₀ := by simp [binomialExpr, d, e, x₂, x, v, z, squareExpr, add, mul, A₀, ρ, exprValue, Function.update]
  have hQ : exprValue I P ρ (quarticExpr full) = Q₀ := by
    cases full <;> simp [quarticExpr, a, b, c, x₂, x, v, z, squareExpr, add, mul, Q₀, b₀, ρ, exprValue, Function.update]
  have hH : exprValue I P ρ (quotientExpr full) = H₀ := by
    cases full <;> simp [quotientExpr, b, c, d, e, x₂, x, v, z, squareExpr, add, mul, neg, H₀, b₀, ρ, exprValue, Function.update, sub_eq_add_neg]
  have hcs : env "e" ≠ 0 ∧ env "c"*env "d"^2 - b₀*env "d"*env "e"+env "a"*env "e"^2 = 0 := by
    cases full <;> simpa [sharedTests, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
      resultantExpr, a, b, c, d, e, v, z, squareExpr, add, mul, neg, b₀, sub_eq_add_neg, mul_assoc] using hc
  have hq : TermIsDefined I P ρ (quarticExpr full) := by cases full <;> simp [quarticExpr, a, b, c, x₂, x, squareExpr, add, mul, v, z, TermIsDefined]
  have hh : TermIsDefined I P ρ (quotientExpr full) := by cases full <;> simp [quotientExpr, b, c, d, e, x₂, x, squareExpr, add, mul, neg, v, z, TermIsDefined]
  change TermIsDefined I P ρ (.pow binomialExpr q) ∧ TermIsDefined I P ρ (inv (root (quarticExpr full))) at ht
  have hp : P.powDefined A₀ (env "q") := by
    simpa [binomialExpr, d, e, q, x₂, x, add, mul, squareExpr, v, z, TermIsDefined, Expr.closed, exprValue, ρ, A₀, Function.update] using ht.1
  have hroot : I.rootDefined Q₀ 2 ∧ I.root Q₀ 2 ≠ 0 := by
    have hr := ht.2
    cases full <;> simpa [inv, root, z, TermIsDefined, exprValue, quarticExpr, a, b, c, add, mul, x₂,
      squareExpr, x, v, Q₀, b₀, ρ, Function.update] using hr
  have hn := L.ne_zero_of_root_ne_zero hroot.1 hroot.2
  have hshift := L.shift 1 1 hp (v := A₀) (e := env "q"+1) (r := P.pow A₀ (env "q")*A₀)
    rfl (by push_cast; ring) (by simp)
  have heq : env "e"^2*Q₀ = A₀*H₀ := by
    have hdiv := division (env "a") b₀ (env "c") (env "d") (env "e") (t^2)
    rw [hcs.2, add_zero] at hdiv
    simpa only [A₀, Q₀, H₀, ← pow_mul, Nat.reduceMul] using hdiv
  refine ⟨?_, ?_, ?_⟩
  · have hr : TermIsDefined I P ρ raised := by
      simpa [raised, binomialExpr, d, e, q, x₂, x, v, z, squareExpr, add, mul, TermIsDefined, Expr.closed, Expr.varList, exprValue, ρ, A₀, Function.update] using hshift.1
    have hi : TermIsDefined I P ρ (inv (quarticExpr full)) := by
      cases full <;> simpa [inv, z, TermIsDefined, exprValue, quarticExpr, a, b, c, add, mul, x₂,
        squareExpr, x, v, Q₀, b₀, ρ, Function.update] using hn
    exact ⟨⟨⟨hr, ht.2⟩, hh, hi⟩, trivial⟩
  · simp [sharedResult, inv, squareExpr, e, v, z, mul, TermIsDefined, exprValue, assignmentWithIntegrals, hcs.1]
  · have hv : exprValue I P ρ raised = P.pow A₀ (env "q")*A₀ := by
      simpa [raised, q, v, z, add, exprValue, hA, ρ, Function.update] using hshift.2
    simp only [sharedResult, sharedResidual, source, mul, inv, squareExpr, root, v, z, exprValue, assignmentWithIntegrals,
      Function.update_self, Function.update_of_ne (by decide : "e" ≠ "I1"), List.map_cons, List.map_nil,
      String.reduceEq, ite_true, ite_false, Int.cast_ofNat]
    change (env "e" ^ (2 : ℤ)) ^ (-1 : ℤ) * ((exprValue I P ρ raised *
      (I.root (exprValue I P ρ (quarticExpr full)) 2) ^ (-1 : ℤ)) *
      (exprValue I P ρ (quotientExpr full)*(exprValue I P ρ (quarticExpr full)) ^ (-1 : ℤ))) =
      P.pow (exprValue I P ρ binomialExpr) (env "q") * (I.root (exprValue I P ρ (quarticExpr full)) 2) ^ (-1 : ℤ)
    rw [hv, hA, hH, hQ, zpow_ofNat]
    simp only [zpow_neg_one]
    have hnorm : (env "e"^2)⁻¹ * (A₀*H₀) * Q₀⁻¹ = 1 := by
      rw [← heq, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hcs.1), one_mul, mul_inv_cancel₀ hn]
    linear_combination (P.pow A₀ (env "q") * (I.root Q₀ 2)⁻¹) * hnorm

/-- On the zero-slope chart the original power is a defined constant. -/
theorem stationary (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" stationaryTests (source full) stationaryResult [("I1", stationaryResidual full)] := by
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t ht => ?_
  have he : env "e" = 0 := by simpa [stationaryTests, e, v, z, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  let ρ := Function.update env "x" t
  change TermIsDefined I P ρ (.pow binomialExpr q) ∧ TermIsDefined I P ρ (inv (root (quarticExpr full))) at ht
  refine ⟨⟨ht.2, trivial⟩, ?_, ?_⟩
  · simpa [stationaryResult, mul, d, q, v, TermIsDefined, exprValue, Expr.closed, binomialExpr, x₂, x, e, squareExpr, add,
      z, ρ, Function.update, he, assignmentWithIntegrals] using ht.1
  · simp [stationaryResult, stationaryResidual, source, binomialExpr, a, d, e, q, x₂, x, v, z, add, mul, squareExpr,
      exprValue, assignmentWithIntegrals, Function.update, he]

end OSR.Toolkit.QuarticRadicalSharedFactor

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.QuarticRadicalSharedFactor

/-- The literal result with only the release selectors. -/
def rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction with
    id := rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.id ++ "AsPrinted"
    conditions := [.ne (add (squareExpr b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0), .int q, .gt (z (-1)) q] }

/-- Keep the original integrand, including its principal square root. -/
def rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction with
    id := rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.id ++ "AtSharedQuadraticFactor"
    conditions := sharedTests true
    result := sharedResult
    integrals := [("I1", sharedResidual true)] }

theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor_holds_real : rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (shared InterpretationLaws.real true)

theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor_holds_complex : rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (shared InterpretationLaws.complex true)

/-- Keep the original integrand, including its principal square root. -/
def rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction with
    id := rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction.id ++ "AtStationaryQuadraticFactor"
    conditions := stationaryTests
    result := stationaryResult
    integrals := [("I1", stationaryResidual true)] }

theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor_holds_real : rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (stationary InterpretationLaws.real true)

theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor_holds_complex : rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex true)

/-- The literal result with only the release selectors. -/
def rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction with
    id := rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.id ++ "AsPrinted"
    conditions := [.int q, .gt (z (-1)) q] }

/-- Keep the original integrand, including its principal square root. -/
def rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction with
    id := rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.id ++ "AtSharedQuadraticFactor"
    conditions := sharedTests false
    result := sharedResult
    integrals := [("I1", sharedResidual false)] }

theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor_holds_real : rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (shared InterpretationLaws.real false)

theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor_holds_complex : rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (shared InterpretationLaws.complex false)

/-- Keep the original integrand, including its principal square root. -/
def rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction with
    id := rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction.id ++ "AtStationaryQuadraticFactor"
    conditions := stationaryTests
    result := stationaryResult
    integrals := [("I1", stationaryResidual false)] }

theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor_holds_real : rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (stationary InterpretationLaws.real false)

theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor_holds_complex : rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex false)

end OSR.Rubi
