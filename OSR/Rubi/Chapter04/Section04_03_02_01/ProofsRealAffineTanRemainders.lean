module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real affine tangent recurrences retaining the quadratic remainder -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealAffineTanRemainder

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def neg := Expr.app1 .neg
def inv (u : Expr) := Expr.pow u (.int (-1))
def sq (u : Expr) := Expr.pow u (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def d := Expr.var "d"
def f := Expr.var "f"
def m := Expr.var "m"
def tangent := Expr.app1 .tan (add (.var "e") (mul f (.var "x")))
def base := add a (mul b tangent)
def factor := add c (mul d tangent)
def slopeRatio := mul d (inv b)
def constantPart := add c (neg (mul a slopeRatio))
def delta := add (sq a) (sq b)
def pow (k : ℤ) := Expr.pow base (add m (.int k))
def basePower := Expr.pow base m
def twiceA := mul (.int 2) a
def common (r : CalculusRule) : CalculusRule :=
  { r with
    shape := .antiderivRec, x := "x", excluded := [], offCutReal := [], offCutComplex := []
    conditions := [b, f, m].map (fun v => .ne v (.int 0)),
    description := "Real affine tangent recurrence with the full quadratic remainder" }

def middle (r : CalculusRule) (square : Bool) : CalculusRule :=
  let constant := if square then sq constantPart else constantPart
  let linear := if square then mul (mul (.int 2) constantPart) slopeRatio else slopeRatio
  let quadratic := if square then mul (sq slopeRatio) base else .int 0
  let h := mul constant (inv twiceA)
  { common r with
    body := mul basePower (if square then sq factor else factor)
    conditions := (common r).conditions ++ [.ne a (.int 0)]
    result := add (add (mul (neg (mul (mul (mul b (inv f)) (inv m)) h)) basePower) (.var "I1"))
      (mul (mul h delta) (.var "I2"))
    integrals := [("I1", mul (add (add linear quadratic) h) (pow 1)), ("I2", pow (-1))] }

def leading (r : CalculusRule) : CalculusRule :=
  { common r with
    body := mul basePower factor
    result := add (add (mul (mul (mul d (inv f)) (inv m)) basePower) (mul (add c (mul a slopeRatio)) (.var "I1")))
      (mul (neg (mul slopeRatio delta)) (.var "I2"))
    integrals := [("I1", basePower), ("I2", pow (-1))] }

end RealAffineTanRemainder

open RealAffineTanRemainder

open Lean.Parser.Tactic in
local macro "read_affine_tan" loc:(location)? : tactic =>
  `(tactic| simp [middle, leading, common, basePower, pow, base, factor, tangent, slopeRatio, constantPart, RealAffineTanRemainder.delta, twiceA,
    RealAffineTanRemainder.a, RealAffineTanRemainder.b, RealAffineTanRemainder.c,
    RealAffineTanRemainder.d, RealAffineTanRemainder.f, RealAffineTanRemainder.m,
    RealAffineTanRemainder.add, RealAffineTanRemainder.mul, RealAffineTanRemainder.neg,
    RealAffineTanRemainder.inv, RealAffineTanRemainder.sq, ConditionHoldsWithPowers,
    assignmentWithIntegralValues, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, IsDifferentiableTerm, exprValue, assignmentWithIntegrals, evalWithPowers,
    DefinedWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one]
    $[$loc]?)

private theorem affine_deriv {a b e f m t : ℝ}
    (hc : Real.cos (e + f * t) ≠ 0)
    (h : RealPowerIsDefined (a + b * Real.tan (e + f * t)) m) :
    HasDerivAt (fun x => (a + b * Real.tan (e + f * x)) ^ m)
      ((a + b * Real.tan (e + f * t)) ^ m * m * (b * ((1 + Real.tan (e + f * t) ^ 2) * f)) *
        (a + b * Real.tan (e + f * t))⁻¹) t := by
  have hU := ((hasDerivAt_real_fieldInterpretation_tan_linear e f t hc).const_mul b).const_add a
  refine (PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun x => a + b * Real.tan (e + f * x)) h hU).congr_deriv ?_
  simp only [PowerExtension.real, FieldInterpretation.real]
  ring

private theorem middle_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (square : Bool) :
    (middle r square).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (middle r square).body := by
  cases square <;> (intro env hc x hF; read_affine_tan at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m at *
    obtain ⟨hb, hf, hm, ha⟩ := hc
    have hcoef := And.intro (Or.inl hb : b ≠ 0 ∨ RealPowerIsDefined b (-1))
      (Or.inl ha : a ≠ 0 ∨ RealPowerIsDefined (2 * a) (-1))
    have hUp := hF.1.2.mono fun _ h => by simpa using PowerDerivativeLaws.real.defined_add_int 1 h
    have hDown := hF.1.2.mono fun _ h => by simpa using PowerDerivativeLaws.real.defined_add_int (-1) h
    have hD := affine_deriv hF.1.1.self_of_nhds hF.1.2.self_of_nhds
    refine ⟨⟨?_, hF.1.1, hDown⟩, fun Φ h1 h2 =>
      ⟨⟨⟨⟨⟨Or.inl hf, Or.inl hm⟩, hcoef⟩, hF.1⟩, hcoef⟩, ?_⟩⟩
    · first | exact ⟨hcoef, hF.1.1, hUp⟩ | exact ⟨⟨⟨hcoef.1, hF.1.1⟩, hcoef⟩, hF.1.1, hUp⟩
    · simp only [← neg_mul]
      refine ((((hD.const_mul _).fun_add h1).fun_add (h2.const_mul _))).congr_deriv ?_
      have hu := hF.1.2.self_of_nhds
      rw [show (a + b * Real.tan (e + f * x)) ^ (m + 1) = _ by
            simpa [PowerExtension.real] using PowerDerivativeLaws.real.pow_add_int _ m 1 hu.ne_zero,
          show (a + b * Real.tan (e + f * x)) ^ (m + -1) = _ by
            simpa [PowerExtension.real] using PowerDerivativeLaws.real.pow_add_int _ m (-1) hu.ne_zero]
      have hu0 := hu.ne_zero
      generalize Real.tan (e + f * x) = t at hu0 ⊢
      generalize (a + b * t) ^ m = u
      field_simp [ha, hb, hf, hm, hu0]
      ring

private theorem leading_holds (E : HeadInterpretation ℝ) (r : CalculusRule) :
    (leading r).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (leading r).body := by
  intro env hc x hF
  read_affine_tan at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m at *
  obtain ⟨hb, hf, hm⟩ := hc
  have hDown := hF.1.2.mono fun _ h => by simpa using PowerDerivativeLaws.real.defined_add_int (-1) h
  have hD := affine_deriv hF.1.1.self_of_nhds hF.1.2.self_of_nhds
  refine ⟨⟨hF.1, hF.1.1, hDown⟩, fun Φ h1 h2 => ⟨⟨⟨⟨Or.inl hf, Or.inl hm⟩, hF.1⟩, Or.inl hb⟩, ?_⟩⟩
  simp only [← neg_mul]
  refine (((hD.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hu := hF.1.2.self_of_nhds
  rw [show (a + b * Real.tan (e + f * x)) ^ (m + -1) = _ by
    simpa [PowerExtension.real] using PowerDerivativeLaws.real.pow_add_int _ m (-1) hu.ne_zero]
  have hu0 := hu.ne_zero
  generalize Real.tan (e + f * x) = t at hu0 ⊢
  generalize (a + b * t) ^ m = u
  field_simp [hb, hf, hm, hu0]
  ring

/-- Retain the term from the constant coefficient of the real tangent quadratic. -/
def rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionRealRemainder : CalculusRule :=
  { middle rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction false with
    id := "integration.rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact middle_holds E rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction false

private theorem affine_instance_5 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionRealRemainder]
  read_affine_tan
  norm_num [RealPowerIsDefined]

/-- Retain the term from the constant coefficient of the real tangent quadratic. -/
def rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionRealRemainder : CalculusRule :=
  { leading rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction with
    id := "integration.rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact leading_holds E rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction

private theorem affine_instance_6 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 2 else
      if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionRealRemainder]
  read_affine_tan
  norm_num [RealPowerIsDefined]

/-- Retain the term from the constant coefficient of the real tangent quadratic. -/
def rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionRealRemainder : CalculusRule :=
  { middle rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction true with
    id := "integration.rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionRealRemainder" }

def rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact middle_holds E rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction true

private theorem affine_instance_21 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionRealRemainder
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then -2 else
      if s = "c" then 2 else if s = "d" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionRealRemainder]
  read_affine_tan
  norm_num [RealPowerIsDefined]

end OSR.Rubi
