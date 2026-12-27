module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real tangent recurrences for a power divided by an affine factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealTanQuotient

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def neg := Expr.app1 .neg
def inv (v : Expr) := Expr.pow v (.int (-1))
def sq (v : Expr) := Expr.pow v (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def d := Expr.var "d"
def f := Expr.var "f"
def n := Expr.var "n"
def tangent := Expr.app1 .tan (add (.var "e") (mul f (.var "x")))
def base := add a (mul b tangent)
def factor := add c (mul d tangent)
def cross := add (mul b c) (neg (mul a d))
def delta := add (sq a) (sq b)
def inner := add (mul a c) (mul b d)
def term (u v w : Expr) := mul (mul u v) w
def poly (u v : Expr) := add u (mul v tangent)
def shift (k : ℤ) := if k = 0 then n else add n (.int k)
def power (k : ℤ) := Expr.pow factor (shift k)

inductive Family where
  | middle | lower | raise

def fromParts (r : CalculusRule) (guards : List Expr) (denom lead : Expr) (k : ℤ)
    (first remainder : Expr) : CalculusRule :=
  { r with
    shape := .antiderivRec
    x := "x"

    body := mul (power 0) (inv base)
    conditions := (f :: a :: guards).map (fun v => .ne v (.int 0))
    result := mul (inv denom)
      (add (add (mul (mul lead (inv f)) (mul (power k) (inv base))) (.var "I1")) (mul delta (.var "I2")))
    integrals := [("I1", mul (power (k - 1)) first),
      ("I2", term (power (k - 1)) remainder (inv (sq base)))]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real tangent quotient recurrence retaining the quadratic remainder" }

def chart (r : CalculusRule) : Family → CalculusRule
  | .middle =>
      let p := poly (add (term (mul a c) d (shift (-1))) (add (mul b (sq c)) (term b (sq d) n)))
        (neg (term d cross (shift (-1))))
      let q := add (term (mul a c) d (add (mul n (sq tangent)) (.int (-1))))
        (add (neg (term (mul a (sq d)) (shift 1) tangent))
          (term b (sq tangent) (poly (neg (add (sq c) (mul (sq d) n))) (term c d (shift (-1))))))
      fromParts r [cross] (term (.int 2) a cross) (neg (mul a inner)) 0 p q
  | .lower =>
      let p := poly (add (mul a (sq c)) (add (term a (sq d) (shift (-1))) (neg (term (mul b c) d n))))
        (neg (mul d (add (term a c (shift (-2))) (term b d n))))
      let q := add (mul a (sq c)) (add (term (mul a c) d (mul (shift 2) tangent))
        (mul (sq tangent) (add (term a (sq d) (shift 1)) (term (mul b d) n factor))))
      fromParts r [] (mul (.int 2) (sq a)) (mul a cross) (-1) p q
  | .raise =>
      let p := poly (add (mul b c) (term a d (shift (-1)))) (neg (term b d n))
      let q := mul (sq tangent) (add (term a d (shift 1)) (mul b (poly (neg c) (mul d n))))
      fromParts r [cross] (term (.int 2) a cross) (neg (sq a)) 1 p q

end RealTanQuotient

open RealTanQuotient

open Lean.Parser.Tactic in
local macro "read_quotient" loc:(location)? : tactic =>
  `(tactic| simp [chart, fromParts, power, shift, tangent, base, factor, cross, RealTanQuotient.inner, RealTanQuotient.delta, term, poly,
    RealTanQuotient.add, RealTanQuotient.mul, RealTanQuotient.neg, RealTanQuotient.inv, RealTanQuotient.sq,
    RealTanQuotient.a, RealTanQuotient.b, RealTanQuotient.c, RealTanQuotient.d, RealTanQuotient.f, RealTanQuotient.n,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, IsDifferentiableTerm, exprValue, assignmentWithIntegrals,
    evalWithPowers, DefinedWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] $[$loc]?)

private theorem quotient_deriv {a b c d e f q x : ℝ}
    (hc : Real.cos (e + f * x) ≠ 0)
    (hu : a + b * Real.tan (e + f * x) ≠ 0)
    (hv : RealPowerIsDefined (c + d * Real.tan (e + f * x)) q) :
    let T := Real.tan (e + f * x)
    let u := a + b * T
    let v := c + d * T
    HasDerivAt (fun y => (c + d * Real.tan (e + f * y)) ^ q * (a + b * Real.tan (e + f * y))⁻¹)
      (v ^ q * (f * (1 + T ^ 2)) * (q * d * v⁻¹ * u⁻¹ - b * u⁻¹ ^ 2)) x := by
  dsimp only
  have hT := hasDerivAt_real_fieldInterpretation_tan_linear e f x hc
  have hU := (hT.const_mul b).const_add a
  have hV := (hT.const_mul d).const_add c
  have hQ := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun y => c + d * Real.tan (e + f * y)) hv hV
  refine (hQ.fun_mul (hU.inv hu)).congr_deriv ?_
  simp only [PowerExtension.real, FieldInterpretation.real, div_eq_mul_inv, ← inv_pow, Pi.inv_apply]
  ring

private theorem defined_shift {u p : ℝ} (h : RealPowerIsDefined u p) (k : ℤ) :
    RealPowerIsDefined u (p + k) := PowerDerivativeLaws.real.defined_add_int k h

private theorem power_shift {u p : ℝ} (h : u ≠ 0) (k : ℤ) :
    u ^ (p + (k : ℝ)) = u ^ p * u ^ k := PowerDerivativeLaws.real.pow_add_int u p k h

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (kind : Family) :
    (chart r kind).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r kind).body := by
  cases kind <;> (intro env hc x hF; read_quotient at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "n" = n at *
    have hcos := hF.1.1
    have hv := hF.1.2
    have hu := hF.2.2.mono fun _ h => h.elim id RealPowerIsDefined.ne_zero
    have hvUp := hv.mono fun _ h => by simpa using defined_shift h 1
    have hvDown := hv.mono fun _ h => by simpa using defined_shift h (-1)
    have hvDown₂ := hv.mono fun _ h => by simpa using defined_shift h (-2)
    have hu0 := hu.self_of_nhds
    have hv0 := hv.self_of_nhds.ne_zero
    refine ⟨?_, fun Φ h1 h2 => ⟨?_, ?_⟩⟩
    · simp [hcos, hv, hvDown, hvDown₂]
      exact hu.mono fun _ h => Or.inl h
    · have hInv := hF.2.2
      first
      | obtain ⟨hf, ha, hd⟩ := hc
        simp [hf, ha, hd, hcos, hInv, hv, hvUp, hvDown]
      | obtain ⟨hf, ha⟩ := hc
        simp [hf, ha, hcos, hInv, hv, hvDown]
  case' middle.refine_3 =>
    have hp := quotient_deriv hcos.self_of_nhds hu0 hv.self_of_nhds
  case' lower.refine_3 =>
    have hp := quotient_deriv hcos.self_of_nhds hu0 hvDown.self_of_nhds
  case' raise.refine_3 =>
    have hp := quotient_deriv hcos.self_of_nhds hu0 hvUp.self_of_nhds
  all_goals
    simp only [← neg_mul]
    refine ((((hp.const_mul _).fun_add h1).fun_add (h2.const_mul _)).const_mul _).congr_deriv ?_
    have hvUp' := power_shift (p := n) hv0 1
    have hvDown' := power_shift (p := n) hv0 (-1)
    have hvDown₂' := power_shift (p := n) hv0 (-2)
    simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, zpow_one, zpow_neg, zpow_ofNat, pow_one] at hvUp' hvDown' hvDown₂'
    simp only [hvUp', hvDown', hvDown₂', ← neg_mul]
    generalize Real.tan (e + f * x) = t at hu0 hv0 ⊢
    generalize (c + d * t) ^ n = v
    generalize hBase : a + b * t = baseAt at hu0 ⊢
    generalize hFactor : c + d * t = factorAt at hv0 ⊢
    first
    | obtain ⟨hf, ha, hd⟩ := hc
      simp only [← neg_mul] at hd
      generalize hCross : b * c + -a * d = crossAt at hd ⊢
      field_simp [hf, ha, hd, hu0, hv0]
      simp only [← hBase, ← hFactor, ← hCross]
      ring
    | obtain ⟨hf, ha⟩ := hc
      field_simp [hf, ha, hu0, hv0]
      simp only [← hBase, ← hFactor]
      ring

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction .middle with
    id := "integration.rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction .middle

private theorem quotient_instance_30 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "n" then (1 / 2) else
      if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionRealRemainder]
  read_quotient
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction .lower with
    id := "integration.rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction .lower

private theorem quotient_instance_31 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "n" then 2 else
      if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionRealRemainder]
  read_quotient
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction .raise with
    id := "integration.rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction .raise

private theorem quotient_instance_33 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "n" then -1 else
      if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionRealRemainder]
  read_quotient
  norm_num [RealPowerIsDefined]

end OSR.Rubi
