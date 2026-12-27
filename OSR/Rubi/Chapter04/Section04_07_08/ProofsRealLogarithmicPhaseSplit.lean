module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules009To046
public import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Split the constant phase of a real logarithmic sine or cosine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace RealLogarithmicPhaseSplit

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def t := Expr.var "x"
def a := Expr.var "a"
def d := Expr.var "d"
def lx (c n : String) : Expr := .app1 .ln (mul (.var c) (.pow t (.var n)))
def z := mul (.var "b") (lx "c" "n")
def weight (external : Bool) : Expr :=
  let W := Expr.pow (mul (.var "h") (add (.var "e") (mul (.var "f") (lx "g" "m")))) (.var "q")
  if external then mul (.pow (mul (.var "i") t) (.var "r")) W else W

def chart (r : CalculusRule) (cosine external : Bool) : CalculusRule :=
  let i := Expr.var "I1"
  let j := Expr.var "I2"
  let C := .app1 .cos (mul d a)
  let S := .app1 .sin (mul d a)
  let θ := mul d z
  { r with
    body := mul (weight external) (.app1 (if cosine then .cos else .sin) (mul d (add a z)))
    result := if cosine then sub (mul C i) (mul S j) else add (mul S i) (mul C j)
    integrals := [("I1", mul (weight external) (.app1 .cos θ)), ("I2", mul (weight external) (.app1 .sin θ))]
    description := "Remove the constant logarithmic phase using real sine and cosine"
    conditions := [] }

open Lean.Parser.Tactic in
macro "read_log_phase" loc:(location)? : tactic =>
  `(tactic| simp [chart, weight, lx, z, t, a, d, RealLogarithmicPhaseSplit.mul, add, sub,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cosine external : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r cosine external).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cosine external).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases cosine <;> cases external <;> intro env _ x hF
  all_goals
    read_log_phase at hF ⊢
    refine ⟨?_, fun Φ hI hJ => ?_⟩
    · simp [hF]
    · rw [mul_add (env "d") (env "a")]
      first
      | exact ((hI.const_mul (Real.sin (env "d" * env "a"))).fun_add (hJ.const_mul (Real.cos (env "d" * env "a")))).congr_deriv (by rw [Real.sin_add]; ring)
      | exact ((hI.const_mul (Real.cos (env "d" * env "a"))).fun_sub (hJ.const_mul (Real.sin (env "d" * env "a")))).congr_deriv (by rw [Real.cos_add]; ring)

/-- Both monomial logarithms still have positive arguments at `x = -1` when
`c = g = -1` and the powers `n = m = 1`. This also works with the extra weight. -/
private theorem negative_input_is_defined (r : CalculusRule) (cosine external : Bool) :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "x" ∨ v = "c" ∨ v = "g" ∨ v = "i" then -1 else 1
    DefinedWithPowers I P env (chart r cosine external).body := by
  cases cosine <;> cases external <;> read_log_phase <;> norm_num [RealPowerIsDefined]
  all_goals exact ⟨1, by norm_num⟩

end RealLogarithmicPhaseSplit

/-- Expand the constant phase, retaining the real power weights. -/
def rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit : CalculusRule :=
  { RealLogarithmicPhaseSplit.chart rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion false false with
    id := "integration.rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit" }

def rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit_holds_real :
    rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicPhaseSplit.holds E rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion false false rfl rfl⟩

private theorem log_phase_sin_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "q" then 2 else 1
    DefinedWithPowers I P env rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.body := by
  simp only [rubi04_07_08Rule025PowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit]
  read_log_phase
  norm_num [RealPowerIsDefined]

/-- Expand the constant phase, retaining the real power weights. -/
def rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit : CalculusRule :=
  { RealLogarithmicPhaseSplit.chart rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion true false with
    id := "integration.rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit" }

def rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit_holds_real :
    rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicPhaseSplit.holds E rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion true false rfl rfl⟩

private theorem log_phase_cos_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "q" then 2 else 1
    DefinedWithPowers I P env rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.body := by
  simp only [rubi04_07_08Rule026PowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit]
  read_log_phase
  norm_num [RealPowerIsDefined]

/-- Expand the constant phase, retaining the real power weights. -/
def rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit : CalculusRule :=
  { RealLogarithmicPhaseSplit.chart rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion false true with
    id := "integration.rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit" }

def rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit_holds_real :
    rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicPhaseSplit.holds E rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansion false true rfl rfl⟩

private theorem log_phase_sin_weighted_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "q" then 2 else 1
    DefinedWithPowers I P env rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit.body := by
  simp only [rubi04_07_08Rule027XPowerTimesPowerOfLinearInLogOfXPowerTimesSinOfLinearInLogOfXPowerExpansionRealPhaseSplit]
  read_log_phase
  norm_num [RealPowerIsDefined]

/-- Expand the constant phase, retaining the real power weights. -/
def rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit : CalculusRule :=
  { RealLogarithmicPhaseSplit.chart rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion true true with
    id := "integration.rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit" }

def rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit_holds_real :
    rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicPhaseSplit.holds E rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansion true true rfl rfl⟩

private theorem log_phase_cos_weighted_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "q" then 2 else 1
    DefinedWithPowers I P env rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit.body := by
  simp only [rubi04_07_08Rule028XPowerTimesPowerOfLinearInLogOfXPowerTimesCosOfLinearInLogOfXPowerExpansionRealPhaseSplit]
  read_log_phase
  norm_num [RealPowerIsDefined]

end OSR.Rubi
