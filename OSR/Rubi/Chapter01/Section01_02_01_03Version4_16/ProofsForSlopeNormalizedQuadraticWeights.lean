module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Factoring out the moving linear weight of a quadratic

Compute the second linear factor by dividing by the slope, not by the
intercept. The normalized factor exists at a zero intercept. The
integer-power identity uses the nonzero quadratic already required by
the input and works for negative powers without a sign restriction.
-/

namespace OSR.Toolkit.AffineWeightedQuadraticSplit

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev squareExpr (u : Expr) : Expr := .pow u (z 2)
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev f := v "f"
abbrev g := v "g"
abbrev p := v "p"
abbrev bCoeff (full : Bool) := if full then b else z 0
abbrev quadratic (full : Bool) : Expr := add (if full then add a (mul b x) else a) (mul c (squareExpr x))
abbrev affinePower : Expr := .pow (add (v "d") (mul (v "e") x)) (v "m")
abbrev linearWeight : Expr := add f (mul g x)
abbrev root (full : Bool) : Condition := .eq
  (add (if full then add (mul c (squareExpr f)) (mul (mul (mul (z (-1)) b) f) g) else mul c (squareExpr f)) (mul a (squareExpr g))) (z 0)
abbrev disc : Condition := .ne (add (squareExpr b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0)
abbrev second (full : Bool) : Expr := mul
  (add (add (mul (bCoeff full) g) (mul (mul (z (-1)) c) f)) (mul (mul c g) x)) (.pow (squareExpr g) (z (-1)))
abbrev integrand (full : Bool) : Expr := mul (mul affinePower linearWeight) (.pow (quadratic full) p)
abbrev shifted (full : Bool) : Expr := mul (mul affinePower (.pow linearWeight (add p (z 1)))) (.pow (second full) p)
abbrev movingTests (full : Bool) : List Condition := [root full, .ne g (z 0), .int p]
abbrev stationaryTests : List Condition := [.eq g (z 0)]
abbrev stationaryResult : Expr := mul f (v "I1")
abbrev stationaryIntegrand (full : Bool) : Expr := mul affinePower (.pow (quadratic full) p)

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem evaluate_split (L : InterpretationLaws I P) {u b c q : K} (n : ℤ)
    (hb : b ≠ 0) (hq : q = b*c) :
    (u * P.pow b ((n : K)+1)) * P.pow c (n : K) = (u * b) * P.pow q (n : K) := by
  rw [← Int.cast_one, ← Int.cast_add, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, hq,
    zpow_add₀ hb, zpow_one, mul_zpow]
  ring

/-- The normalization by `g²` needs no test on the intercept `f`. -/
theorem moving_holds (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" (movingTests full) (integrand full) (v "I1") [("I1", shifted full)] := by
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t hF => ?_
  let ρ := Function.update env "x" t
  let l := env "f"+env "g"*t
  let b₀ := if full then env "b" else 0
  let q₀ := env "a"+b₀*t+env "c"*t^2
  let r := (b₀*env "g"-env "c"*env "f"+env "c"*env "g"*t) * (env "g"^2)⁻¹
  have hcs : (env "c"*env "f"^2 - b₀*env "f"*env "g" + env "a"*env "g"^2 = 0) ∧
      env "g" ≠ 0 ∧ ∃ k : ℤ, env "p" = k := by
    cases full <;> simpa [movingTests, root, b₀, sub_eq_add_neg, g, p, a, b, c, f, z, v, add, mul, squareExpr,
      AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  obtain ⟨hroot, hg, k, hk⟩ := hcs
  have hF' : TermIsDefined I P ρ affinePower ∧ P.powDefined q₀ (env "p") := by
    cases full <;> simpa [integrand, quadratic, linearWeight, q₀, b₀, p, a, b, c, f, g, x, v, z, add, mul, squareExpr,
      TermIsDefined, Expr.closed, exprValue, ρ, Function.update] using hF
  have hqr : q₀ = l*r := by
    dsimp [q₀, l, r]
    field_simp [hg]
    linear_combination hroot
  have hq := L.pow.ne_zero _ _ hF'.2
  have hb := left_ne_zero_of_mul (hqr ▸ hq)
  have hr := right_ne_zero_of_mul (hqr ▸ hq)
  have hbpow : P.powDefined l (env "p"+1) := by
    rw [hk, ← Int.cast_one, ← Int.cast_add]
    exact L.pow.int_defined _ _ hb
  have hrpow : P.powDefined r (env "p") := by
    rw [hk]
    exact L.pow.int_defined _ k hr
  refine ⟨?_, by simp [v, TermIsDefined], ?_⟩
  · cases full <;> simpa [shifted, AllIntegrandsDefined, second, bCoeff, mul, add, linearWeight, squareExpr, a, b, c, f, g, p, z, v, x,
      TermIsDefined, exprValue, Expr.closed, Expr.varList, ρ, l, r, b₀, Function.update, hg, sub_eq_add_neg] using
      And.intro (And.intro hF'.1 hbpow) hrpow
  · have h := evaluate_split L (u := exprValue I P ρ affinePower) k hb hqr
    rw [← hk] at h
    cases full <;> simpa [shifted, integrand, quadratic, second, bCoeff, mul, linearWeight, add, a, b, c, f, g, p, z, v, x,
      squareExpr, exprValue, assignmentWithIntegrals, ρ, l, r, q₀, b₀, Function.update, sub_eq_add_neg] using h

/-- When the linear weight is stationary, pull it out as a constant. -/
theorem stationary_holds (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" stationaryTests (integrand full) stationaryResult
      [("I1", stationaryIntegrand full)] := by
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t hF => ?_
  have hg : env "g" = 0 := by simpa [stationaryTests, g, v, z, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue] using hc
  refine ⟨?_, ?_, ?_⟩
  · simpa [integrand, stationaryIntegrand, AllIntegrandsDefined, linearWeight, add, mul, f, g, x, v, TermIsDefined] using hF
  · simp [stationaryResult, f, v, mul, TermIsDefined]
  · simp [stationaryResult, stationaryIntegrand, integrand, exprValue, assignmentWithIntegrals,
      f, g, x, v, linearWeight, add, mul, Function.update, hg, mul_assoc, mul_left_comm, mul_comm]

end OSR.Toolkit.AffineWeightedQuadraticSplit

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.AffineWeightedQuadraticSplit

/-- Keep the written logical selectors without assuming a nonzero intercept. -/
def rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:36"
    id := rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting.id ++ "AsPrinted", conditions := [disc, root true, .int p] }

/-- Keep the integrand and use the indicated factorization chart. -/
def rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted with
    id := rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting.id ++ "WithSlopeNormalizedFactor"
    result := v "I1"
    integrals := [("I1", shifted true)]
    conditions := movingTests true }

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor_holds_real :
    rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (moving_holds InterpretationLaws.real true)

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor_holds_complex :
    rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving_holds InterpretationLaws.complex true)

/-- Keep the integrand and use the indicated factorization chart. -/
def rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted with
    id := rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting.id ++ "AtStationaryLinearWeight"
    result := stationaryResult
    integrals := [("I1", stationaryIntegrand true)]
    conditions := stationaryTests }

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight_holds_real :
    rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (stationary_holds InterpretationLaws.real true)

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight_holds_complex :
    rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_holds InterpretationLaws.complex true)

/-- Keep the written logical selectors without assuming a nonzero intercept. -/
def rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:37"
    id := rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted", conditions := [root false, .or (.int p) (.gt a (z 0)), .or (.int p) (.gt f (z 0)), .or (.int p) (.eq p (z (-1)))] }

/-- Keep the integrand and use the indicated factorization chart. -/
def rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted with
    id := rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.id ++ "WithSlopeNormalizedFactor"
    result := v "I1"
    integrals := [("I1", shifted false)]
    conditions := movingTests false }

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor_holds_real :
    rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (moving_holds InterpretationLaws.real false)

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor_holds_complex :
    rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving_holds InterpretationLaws.complex false)

/-- Keep the integrand and use the indicated factorization chart. -/
def rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted with
    id := rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting.id ++ "AtStationaryLinearWeight"
    result := stationaryResult
    integrals := [("I1", stationaryIntegrand false)]
    conditions := stationaryTests }

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight_holds_real :
    rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (stationary_holds InterpretationLaws.real false)

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight_holds_complex :
    rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_holds InterpretationLaws.complex false)

end OSR.Rubi
