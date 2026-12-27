module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Split the constant term of a real squared logarithmic phase -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace RealSquareLogPhase

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def sq (v : Expr) := Expr.pow v (.int 2)
def t := Expr.var "x"
def a := Expr.var "a"
def d := Expr.var "d"
def u := mul (.var "b") (.app1 .ln (mul (.var "c") (.pow t (.var "n"))))
def weight (external : Bool) (H : Expr) : Expr :=
  if external then mul (.pow (mul (.var "e") t) (.var "m")) H else H

def chart (r : CalculusRule) (cosine external : Bool) : CalculusRule :=
  let i := Expr.var "I1"
  let j := Expr.var "I2"
  let A := mul d (sq a)
  let C := Expr.app1 .cos A
  let S := Expr.app1 .sin A
  let θ := mul d (mul u (add (mul (.int 2) a) u))
  { r with
    body := weight external (.app1 (if cosine then .cos else .sin) (mul d (sq (add a u))))
    result := if cosine then sub (mul C i) (mul S j) else add (mul S i) (mul C j)
    integrals := [("I1", weight external (.app1 .cos θ)), ("I2", weight external (.app1 .sin θ))]
    description := "Remove the constant term of the squared logarithmic phase by real addition formulas"
    conditions := [] }

open Lean.Parser.Tactic in
macro "read_square_log" loc:(location)? : tactic =>
  `(tactic| simp [chart, weight, u, sq, t, a, d, RealSquareLogPhase.mul, add, sub,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, intValue_real_two] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cosine external : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r cosine external).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cosine external).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases cosine <;> cases external <;> intro env _ x hF
  all_goals
    read_square_log at hF ⊢
    have expand (a d u : ℝ) : d * (a + u)^2 = d*a^2 + d * (u * (2*a+u)) := by ring
    refine ⟨hF, fun Φ hI hJ => ?_⟩
    rw [expand]
    first
    | exact ((hI.const_mul (Real.sin (env "d" * env "a" ^ 2))).fun_add
          (hJ.const_mul (Real.cos (env "d" * env "a" ^ 2)))).congr_deriv (by simp only [Real.sin_add, mul_add, mul_assoc, mul_left_comm, mul_comm])
    | exact ((hI.const_mul (Real.cos (env "d" * env "a" ^ 2))).fun_sub
          (hJ.const_mul (Real.sin (env "d" * env "a" ^ 2)))).congr_deriv (by simp only [Real.cos_add, mul_sub, mul_assoc, mul_left_comm, mul_comm])

end RealSquareLogPhase

/-- Split the constant term of the squared phase without complex exponentials. -/
def rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit : CalculusRule :=
  { RealSquareLogPhase.chart rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion false false with id := "integration.rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit" }

def rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit_holds_real :
    rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning],
    fun E _ => RealSquareLogPhase.holds E rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansion false false rfl rfl⟩

private theorem square_log_sin_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "d" then Real.pi / 4 else 1
    DefinedWithPowers I P env rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.body := by
  simp only [rubi04_07_09Rule101SinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit]
  read_square_log
  norm_num [RealPowerIsDefined]

/-- Split the constant term of the squared phase without complex exponentials. -/
def rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit : CalculusRule :=
  { RealSquareLogPhase.chart rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion true false with id := "integration.rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit" }

def rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit_holds_real :
    rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning],
    fun E _ => RealSquareLogPhase.holds E rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansion true false rfl rfl⟩

private theorem square_log_cos_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "d" then Real.pi / 4 else 1
    DefinedWithPowers I P env rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.body := by
  simp only [rubi04_07_09Rule102CosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit]
  read_square_log
  norm_num [RealPowerIsDefined]

/-- Split the constant term of the squared phase without complex exponentials. -/
def rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit : CalculusRule :=
  { RealSquareLogPhase.chart rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion false true with id := "integration.rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit" }

def rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit_holds_real :
    rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning],
    fun E _ => RealSquareLogPhase.holds E rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansion false true rfl rfl⟩

private theorem square_log_sin_weighted_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "d" then Real.pi / 4 else 1
    DefinedWithPowers I P env rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.body := by
  simp only [rubi04_07_09Rule103XPowerTimesSinOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit]
  read_square_log
  norm_num [RealPowerIsDefined]

/-- Split the constant term of the squared phase without complex exponentials. -/
def rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit : CalculusRule :=
  { RealSquareLogPhase.chart rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion true true with id := "integration.rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit" }

def rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit_holds_real :
    rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning],
    fun E _ => RealSquareLogPhase.holds E rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansion true true rfl rfl⟩

private theorem square_log_cos_weighted_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "d" then Real.pi / 4 else 1
    DefinedWithPowers I P env rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit.body := by
  simp only [rubi04_07_09Rule104XPowerTimesCosOfSquareOfLinearInLogOfXPowerExpansionRealPhaseSplit]
  read_square_log
  norm_num [RealPowerIsDefined]

end OSR.Rubi
