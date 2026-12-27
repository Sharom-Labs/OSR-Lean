module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real recurrences for an affine power divided by an affine tangent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealAffineOverTangent

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def neg := Expr.app1 .neg
def inv (v : Expr) := Expr.pow v (.int (-1))
def sq (v : Expr) := Expr.pow v (.int 2)
def term (u v w : Expr) := mul (mul u v) w
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def d := Expr.var "d"
def f := Expr.var "f"
def m := Expr.var "m"
def angle := add (.var "e") (mul f (.var "x"))
def tangent := Expr.app1 .tan angle
def base := add a (mul b tangent)
def affine := add c (mul d (.var "x"))
def shift (k : ℤ) := if k = 0 then m else add m (.int k)
def power (k : ℤ) := Expr.pow affine (shift k)
def quotient (k : ℤ) := mul (power k) (inv base)
def delta := add (sq a) (sq b)

inductive Family where
  | lower | raise

def fromParts (r : CalculusRule) (guards : List Expr) (coeff : Expr) (u v i j : Expr)
    (terms : Expr × Expr) : CalculusRule :=
  { r with
    shape := .antiderivRec
    x := "x"
    body := quotient 0
    result := mul (inv coeff) (add (add u v) (add (mul i (.var "I1")) (mul j (.var "I2"))))
    conditions := guards.map (fun v => .ne v (.int 0))
    integrals := [("I1", terms.1), ("I2", terms.2)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real affine-over-tangent recurrence retaining the quadratic remainder" }

def chart (r : CalculusRule) : Family → CalculusRule
  | .lower =>
      let k := mul d (shift 1)
      fromParts r [a, b, d, f, shift 1] (term (.int 2) (mul a b) (mul f k))
        (mul (mul b f) (power 1)) (mul (neg (mul (sq a) k)) (quotient 0))
        (term (sq a) k (mul d m)) (neg (term delta b (mul f k)))
        (quotient (-1), term (power 0) (sq tangent) (inv (sq base)))
  | .raise =>
      let k := mul d (shift 1)
      let j := mul d (shift 2)
      fromParts r [a, b, d, shift 1, shift 2] (term a b (mul k j))
        (mul (mul a f) (power 2)) (mul (term a b j) (quotient 1))
        (term (.int 2) (sq b) (mul f j)) (neg (mul (mul f j) delta))
        (quotient 1, term (power 1) (add a (term (.int 2) b tangent)) (inv (sq base)))

end RealAffineOverTangent

open RealAffineOverTangent

open Lean.Parser.Tactic in
local macro "read_affine_quotient" loc:(location)? : tactic =>
  `(tactic| simp [chart, fromParts, power, shift, tangent, angle, base, affine, quotient, RealAffineOverTangent.delta, term,
    RealAffineOverTangent.add, RealAffineOverTangent.mul, RealAffineOverTangent.neg,
    RealAffineOverTangent.inv, RealAffineOverTangent.sq, RealAffineOverTangent.a, RealAffineOverTangent.b,
    RealAffineOverTangent.c, RealAffineOverTangent.d, RealAffineOverTangent.f, RealAffineOverTangent.m,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, IsDifferentiableTerm, exprValue, assignmentWithIntegrals,
    evalWithPowers, DefinedWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] $[$loc]?)

private theorem affine_deriv {c d m x : ℝ} (h : RealPowerIsDefined (c + d * x) m) :
    HasDerivAt (fun y => (c + d * y) ^ m) ((c + d * x) ^ m * m * d * (c + d * x)⁻¹) x := by
  have hW := ((hasDerivAt_id x).const_mul d).const_add c
  have hP := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun y => c + d * y) h hW
  refine hP.congr_deriv ?_
  simp only [PowerExtension.real, FieldInterpretation.real, div_eq_mul_inv]
  ring

private theorem affine_quotient_deriv {a b c d e f m x : ℝ}
    (hc : Real.cos (e + f * x) ≠ 0)
    (hu : a + b * Real.tan (e + f * x) ≠ 0)
    (hw : RealPowerIsDefined (c + d * x) m) :
    let T := Real.tan (e + f * x)
    let u := a + b * T
    let w := c + d * x
    HasDerivAt (fun y => (c + d * y) ^ m * (a + b * Real.tan (e + f * y))⁻¹)
      (w ^ m * (m * d * w⁻¹ * u⁻¹ - b * f * (1 + T ^ 2) * u⁻¹ ^ 2)) x := by
  dsimp only
  have hT := hasDerivAt_real_fieldInterpretation_tan_linear e f x hc
  have hU := (hT.const_mul b).const_add a
  refine ((affine_deriv hw).fun_mul (hU.inv hu)).congr_deriv ?_
  simp only [FieldInterpretation.real, div_eq_mul_inv, ← inv_pow, Pi.inv_apply]
  ring

private theorem defined_shift {u p : ℝ} (h : RealPowerIsDefined u p) (k : ℤ) :
    RealPowerIsDefined u (p + k) := PowerDerivativeLaws.real.defined_add_int k h

private theorem power_shift {u p : ℝ} (h : u ≠ 0) (k : ℤ) :
    u ^ (p + (k : ℝ)) = u ^ p * u ^ k := PowerDerivativeLaws.real.pow_add_int u p k h

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (kind : Family) :
    (chart r kind).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r kind).body := by
  cases kind <;> (intro env hc x hF; read_affine_quotient at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
    obtain ⟨ha, hb, hd, h4, h5⟩ := hc
    have hw := hF.1
    have hcos := hF.2.1
    have hInv := hF.2.2
    have hu := hInv.mono fun _ h => h.elim id RealPowerIsDefined.ne_zero
    have hwUp := hw.mono fun _ h => by simpa using defined_shift h 1
    have hwUp₂ := hw.mono fun _ h => by simpa using defined_shift h 2
    have hwDown := hw.mono fun _ h => by simpa using defined_shift h (-1)
    have hu0 := hu.self_of_nhds
    have hw0 := hw.self_of_nhds.ne_zero
    refine ⟨?_, fun Φ h1 h2 => ⟨?_, ?_⟩⟩
    · simp [hcos, hInv, hw, hwUp, hwDown]
      exact hu.mono fun _ h => Or.inl h
    · simp [ha, hb, hd, h4, h5, hcos, hInv, hw, hwUp, hwUp₂]
  case' lower.refine_3 =>
    have hp := affine_deriv hwUp.self_of_nhds
    have hq := affine_quotient_deriv hcos.self_of_nhds hu0 hw.self_of_nhds
  case' raise.refine_3 =>
    have hp := affine_deriv hwUp₂.self_of_nhds
    have hq := affine_quotient_deriv hcos.self_of_nhds hu0 hwUp.self_of_nhds
  all_goals
    simp only [← neg_mul]
    refine ((((hp.const_mul _).fun_add (hq.const_mul _)).fun_add
      ((h1.const_mul _).fun_add (h2.const_mul _))).const_mul _).congr_deriv ?_
    have hwUp' := power_shift (p := m) hw0 1
    have hwUp₂' := power_shift (p := m) hw0 2
    have hwDown' := power_shift (p := m) hw0 (-1)
    simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat, zpow_one, zpow_neg, zpow_ofNat] at hwUp' hwUp₂' hwDown'
    simp only [hwUp', hwUp₂', hwDown']
    generalize Real.tan (e + f * x) = t at hu0 ⊢
    generalize (c + d * x) ^ m = w
    generalize c + d * x = affineAt at hw0 ⊢
    generalize hBase : a + b * t = baseAt at hu0 ⊢
  case lower.refine_3 =>
    generalize hNext : m + 1 = nextAt at h5 ⊢
    field_simp [ha, hb, hd, h4, h5, hu0, hw0]
    simp only [← hBase, ← hNext]
    ring
  case raise.refine_3 =>
    generalize hNext : m + 1 = nextAt at h4 ⊢
    generalize hNext₂ : m + 2 = next₂At at h5 ⊢
    field_simp [ha, hb, hd, h4, h5, hu0, hw0]
    simp only [← hBase, ← hNext, ← hNext₂]
    ring

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_10Rule008LinearPowerOverLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_10Rule008LinearPowerOverLinearInTanReduction .lower with
    id := "integration.rubi04_03_10Rule008LinearPowerOverLinearInTanReductionRealRemainder" }

def rubi04_03_10Rule008LinearPowerOverLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_10Rule008LinearPowerOverLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_10Rule008LinearPowerOverLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_10Rule008LinearPowerOverLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule008LinearPowerOverLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule008LinearPowerOverLinearInTanReduction .lower

private theorem affine_quotient_instance_8 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_10Rule008LinearPowerOverLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_10Rule008LinearPowerOverLinearInTanReductionRealRemainder]
  read_affine_quotient
  norm_num [RealPowerIsDefined]

/-- Keep the real remainder proportional to `a² + b²`. -/
def rubi04_03_10Rule010LinearPowerOverLinearInTanReductionRealRemainder : CalculusRule :=
  { chart rubi04_03_10Rule010LinearPowerOverLinearInTanReduction .raise with
    id := "integration.rubi04_03_10Rule010LinearPowerOverLinearInTanReductionRealRemainder" }

def rubi04_03_10Rule010LinearPowerOverLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_10Rule010LinearPowerOverLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_10Rule010LinearPowerOverLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_10Rule010LinearPowerOverLinearInTanReductionRealRemainder.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule010LinearPowerOverLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule010LinearPowerOverLinearInTanReduction .raise

private theorem affine_quotient_instance_10 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_10Rule010LinearPowerOverLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_10Rule010LinearPowerOverLinearInTanReductionRealRemainder]
  read_affine_quotient
  norm_num [RealPowerIsDefined]

end OSR.Rubi
