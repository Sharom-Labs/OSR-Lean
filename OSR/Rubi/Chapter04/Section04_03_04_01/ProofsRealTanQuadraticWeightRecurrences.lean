module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_04_01.StatedRules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real tangent recurrences for one power with a quadratic weight -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealTanQuadraticWeight

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def neg := Expr.app1 .neg
def inv (u : Expr) := Expr.pow u (.int (-1))
def sq (u : Expr) := Expr.pow u (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def f := Expr.var "f"
def m := Expr.var "m"
def tangent := Expr.app1 .tan (add (.var "e") (mul f (.var "x")))
def base := add a (mul b tangent)
def delta := add (sq a) (sq b)
def shift (e : Expr) (k : ℤ) := if k = 0 then e else add e (.int k)


def offset := Expr.var "A"
def curvature := Expr.var "C"
def slope (full : Bool) := if full then Expr.var "B" else .int 0

def term (u v w : Expr) := mul (mul u v) w
def poly (constant linear : Expr) := add constant (mul linear tangent)
def weight (full : Bool) := add (poly offset (slope full)) (mul curvature (sq tangent))

def power (i : ℤ) := Expr.pow base (shift m i)

def chart (r : CalculusRule) (full : Bool) : CalculusRule :=
  let B := slope full
  let hi := shift m 1
  let lo := shift m (-1)
  let D := add (mul offset b) (neg (mul a B))
  let H := add (mul a (add offset (neg curvature))) (mul b B)
  let p := poly (add (mul b B) (mul a (add (mul offset (shift (mul (.int 2) m) 1)) (neg curvature))))
    (neg (add (term b curvature lo) (mul D hi)))
  let q := mul tangent (poly (term a B lo)
    (poly (add (mul a (add offset (mul curvature (shift (mul (.int 2) m) (-1))))) (neg (mul b B)))
      (mul b (add (mul offset hi) (mul curvature lo)))))
  { r with
    shape := .antiderivRec
    x := "x"
    body := mul (power 0) (weight full)
    conditions := [a, f, m].map (fun v => .ne v (.int 0))
    result := mul (inv (term (.int 2) (sq a) m))
      (add (add (mul (mul (neg (mul a H)) (inv f)) (mul tangent (power 0))) (.var "I1"))
        (mul delta (.var "I2")))
    integrals := [("I1", mul (power 1) p), ("I2", mul (power (-1)) q)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real tangent recurrence for a quadratic weight retaining the quadratic remainder" }

end RealTanQuadraticWeight

open RealTanQuadraticWeight

open Lean.Parser.Tactic in
local macro "read_quadratic_weight" loc:(location)? : tactic =>
  `(tactic| simp [chart, tangent, base, power, shift, term, poly, weight, offset, curvature, RealTanQuadraticWeight.slope,
    RealTanQuadraticWeight.delta, RealTanQuadraticWeight.add, RealTanQuadraticWeight.mul,
    RealTanQuadraticWeight.neg, RealTanQuadraticWeight.inv, RealTanQuadraticWeight.sq,
    RealTanQuadraticWeight.a, RealTanQuadraticWeight.b, RealTanQuadraticWeight.f, RealTanQuadraticWeight.m,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, IsDifferentiableTerm, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] $[$loc]?)

private theorem tangent_power_deriv {a b e f m x : ℝ}
    (hc : Real.cos (e + f * x) ≠ 0)
    (hu : RealPowerIsDefined (a + b * Real.tan (e + f * x)) m) :
    let T := Real.tan (e + f * x)
    let u := a + b * T
    HasDerivAt (fun y => Real.tan (e + f * y) * (a + b * Real.tan (e + f * y)) ^ m)
      (u ^ m * (f * (1 + T ^ 2)) * (1 + m * b * T * u⁻¹)) x := by
  dsimp only
  have hT := hasDerivAt_real_fieldInterpretation_tan_linear e f x hc
  have hU := (hT.const_mul b).const_add a
  have hP := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun y => a + b * Real.tan (e + f * y)) hu hU
  refine (hT.fun_mul hP).congr_deriv ?_
  simp only [PowerExtension.real, FieldInterpretation.real, div_eq_mul_inv]
  ring

private theorem defined_shift {u p : ℝ} (h : RealPowerIsDefined u p) (k : ℤ) :
    RealPowerIsDefined u (p + k) := PowerDerivativeLaws.real.defined_add_int k h

private theorem power_shift {u p : ℝ} (h : u ≠ 0) (k : ℤ) :
    u ^ (p + (k : ℝ)) = u ^ p * u ^ k := PowerDerivativeLaws.real.pow_add_int u p k h

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (full : Bool) :
    (chart r full).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r full).body := by
  cases full <;> (intro env hc x hF; read_quadratic_weight at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
      env "A" = A, env "B" = B, env "C" = C at *
    have hcos := hF.1.1
    have hu := hF.1.2
    have huUp := hu.mono fun _ h => by simpa using defined_shift h 1
    have huDown := hu.mono fun _ h => by simpa using defined_shift h (-1)
    have hu0 := hu.self_of_nhds.ne_zero
    obtain ⟨ha, hf, hm⟩ := hc
    refine ⟨by simp [hcos, huUp, huDown], fun Φ hI hJ => ⟨by simp [ha, hf, hm, hcos, hu], ?_⟩⟩
    have hp := tangent_power_deriv hcos.self_of_nhds hu.self_of_nhds
    simp only [← neg_mul]
    refine ((((hp.const_mul _).fun_add hI).fun_add (hJ.const_mul _)).const_mul _).congr_deriv ?_
    have huUp' := power_shift (p := m) hu0 1
    have huDown' := power_shift (p := m) hu0 (-1)
    simp only [Int.cast_one, Int.cast_neg, zpow_one, zpow_neg] at huUp' huDown'
    simp only [huUp', huDown']
    generalize Real.tan (e + f * x) = t at hu0 ⊢
    generalize (a + b * t) ^ m = u
    generalize hBase : a + b * t = baseAt at hu0 ⊢
    field_simp [ha, hf, hm, hu0]
    simp only [← hBase]
    ring

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction true with
    id := "integration.rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionRealRemainder" }

def rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionRealRemainder_holds_real :
    rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction true

private theorem quadratic_weight_instance_5 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "A" then 2 else if s = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReductionRealRemainder]
  read_quadratic_weight
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction false with
    id := "integration.rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder" }

def rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder_holds_real :
    rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction false

private theorem quadratic_weight_instance_6 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "A" then 2 else if s = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReductionRealRemainder]
  read_quadratic_weight
  norm_num [RealPowerIsDefined]

end OSR.Rubi
