module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_10.StatedRules001To004
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Real logarithmic integration by parts for affine-weighted cosecants -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealCosecantLogParts

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def inv (u : Expr) := Expr.pow u (.int (-1))
def f := Expr.var "f"
def m := Expr.var "m"
def d := Expr.var "d"
def x := Expr.var "x"
def phase (shifted : Bool) : Expr := if shifted then
  add (.var "e") (mul (.var "k") (.const .pi)) else .var "e"
def angle (shifted : Bool) := add (phase shifted) (mul f x)
def affine := add (.var "c") (mul d x)
def logAbs (u : Expr) := Expr.app1 .ln (.app1 .abs u)
def primitive (shifted : Bool) : Expr :=
  let z := angle shifted
  mul (inv f) (sub (logAbs (.app1 .sin z)) (logAbs (add (.int 1) (.app1 .cos z))))

def chart (r : CalculusRule) (shifted : Bool) : CalculusRule :=
  let j := primitive shifted
  { r with
    shape := .antiderivRec
    x := "x"
    body := mul (.pow affine m) (.app1 .csc (angle shifted))
    result := sub (mul (.pow affine m) j) (mul (mul d m) (.var "I1"))
    integrals := [("I1", mul (.pow affine (sub m (.int 1))) j)]
    independent := (if shifted then ["k"] else []) ++ ["c", "d", "e", "f", "m"]
    description := "Integration by parts with a real logarithmic cosecant primitive"
    conditions := [.ne f (.int 0)] }

private theorem one_add_cos_ne {z : ℝ} (h : Real.sin z ≠ 0) : 1 + Real.cos z ≠ 0 := by
  have hsq := Real.sin_sq_add_cos_sq z
  intro h0
  have hcos : Real.cos z = -1 := by linarith
  rw [hcos] at hsq
  exact h (by nlinarith)

private theorem log_csc_primitive {e f x : ℝ} (hf : f ≠ 0) (hs : Real.sin (e + f * x) ≠ 0) :
    HasDerivAt (fun y => f⁻¹ * (Real.log (Real.sin (e + f * y)) - Real.log (1 + Real.cos (e + f * y))))
      (Real.sin (e + f * x))⁻¹ x := by
  have hz := ((hasDerivAt_id' x).const_mul f).const_add e
  have hc := one_add_cos_ne hs
  refine (((hz.sin.log hs).fun_sub ((hz.cos.const_add 1).log hc)).const_mul f⁻¹).congr_deriv ?_
  have hsq := Real.sin_sq_add_cos_sq (e + f * x)
  field_simp [hf, hs, hc]
  nlinarith

open Lean.Parser.Tactic in
macro "read_cosecant_parts" loc:(location)? : tactic =>
  `(tactic| simp [chart, primitive, angle, phase, affine, logAbs, RealCosecantLogParts.add,
    RealCosecantLogParts.sub, RealCosecantLogParts.mul, RealCosecantLogParts.inv,
    RealCosecantLogParts.f, RealCosecantLogParts.m, RealCosecantLogParts.d,
    RealCosecantLogParts.x, ConditionHoldsWithPowers, assignmentWithIntegralValues,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, Real.log_abs,
    Real.rpow_neg_one, intValue_real_neg_one, RealFunctions.csc] $[$loc]?)

private theorem weight_parts {c d m x : ℝ} {j : ℝ → ℝ} {t : ℝ}
    (hw : RealPowerIsDefined (c + d * x) m) (hj : HasDerivAt j t x)
    {Φ : ℝ → ℝ} (hΦ : HasDerivAt Φ ((c + d * x) ^ (m - 1) * j x) x) :
    HasDerivAt (fun y => (c + d * y) ^ m * j y - d * m * Φ y) ((c + d * x) ^ m * t) x := by
  have hW := ((hasDerivAt_id' x).const_mul d).const_add c
  have hP := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun y => c + d * y) hw hW
  have he := PowerDerivativeLaws.real.pow_add_int (c + d * x) m (-1) hw.ne_zero
  simp only [PowerExtension.real, FieldInterpretation.real, div_eq_mul_inv, Int.cast_neg, Int.cast_one,
    zpow_neg, zpow_one, ← sub_eq_add_neg] at hP he
  refine ((hP.fun_mul hj).sub (hΦ.const_mul (d * m))).congr_deriv ?_
  rw [he]
  ring

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (shifted : Bool) :
    (chart r shifted).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r shifted).body := by
  cases shifted <;> (intro env hf x hF; read_cosecant_parts at hf hF ⊢)
  all_goals
    generalize env "e" + env "k" * Real.pi = e at *
    have hw := hF.1
    have hs := hF.2
    have hc := hs.mono fun _ h => one_add_cos_ne h
    have hw' : ∀ᶠ v in 𝓝 x, RealPowerIsDefined (env "c" + env "d" * v) (env "m" + -1) := hw.mono fun _ h => by simpa only [PowerExtension.real, RealPowerIsDefined, Int.cast_neg, Int.cast_one] using PowerDerivativeLaws.real.defined_add_int (-1) h
    refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp [sub_eq_add_neg, hw', hf, hs, hc]
    · simp [hw, hf, hs, hc]
    · exact weight_parts hw.self_of_nhds (log_csc_primitive hf hs.self_of_nhds) hΦ

end RealCosecantLogParts

open RealCosecantLogParts

/-- A real logarithm replaces the printed complex exponential. -/
def rubi04_05_10Rule001LinearPowerTimesCscReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_05_10Rule001LinearPowerTimesCscReduction true with
    id := "integration.rubi04_05_10Rule001LinearPowerTimesCscReductionRealLogarithmicParts" }

def rubi04_05_10Rule001LinearPowerTimesCscReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_05_10Rule001LinearPowerTimesCscReductionRealLogarithmicParts_holds_real :
    rubi04_05_10Rule001LinearPowerTimesCscReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_05_10Rule001LinearPowerTimesCscReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <|
  ⟨by simp [rubi04_05_10Rule001LinearPowerTimesCscReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => chart_holds E rubi04_05_10Rule001LinearPowerTimesCscReduction true⟩

/-- `e=π/2, k=x=0, c=d=f=m=1`: the integrand has derivative `1`. -/
private theorem cosecant_parts_instance_1 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_05_10Rule001LinearPowerTimesCscReductionRealLogarithmicParts
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 2 else if s = "k" ∨ s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_05_10Rule001LinearPowerTimesCscReductionRealLogarithmicParts]
  read_cosecant_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two]

/-- A real logarithm replaces the printed complex exponential. -/
def rubi04_05_10Rule002LinearPowerTimesCscReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_05_10Rule002LinearPowerTimesCscReduction true with
    id := "integration.rubi04_05_10Rule002LinearPowerTimesCscReductionRealLogarithmicParts" }

def rubi04_05_10Rule002LinearPowerTimesCscReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_05_10Rule002LinearPowerTimesCscReductionRealLogarithmicParts_holds_real :
    rubi04_05_10Rule002LinearPowerTimesCscReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_05_10Rule002LinearPowerTimesCscReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <|
  ⟨by simp [rubi04_05_10Rule002LinearPowerTimesCscReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => chart_holds E rubi04_05_10Rule002LinearPowerTimesCscReduction true⟩

/-- `e=π/2, k=x=0, c=d=f=m=1`: the integrand has derivative `1`. -/
private theorem cosecant_parts_instance_2 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_05_10Rule002LinearPowerTimesCscReductionRealLogarithmicParts
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 2 else if s = "k" ∨ s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_05_10Rule002LinearPowerTimesCscReductionRealLogarithmicParts]
  read_cosecant_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two]

/-- A real logarithm replaces the printed complex exponential. -/
def rubi04_05_10Rule003LinearPowerTimesCscReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_05_10Rule003LinearPowerTimesCscReduction false with
    id := "integration.rubi04_05_10Rule003LinearPowerTimesCscReductionRealLogarithmicParts" }

def rubi04_05_10Rule003LinearPowerTimesCscReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_05_10Rule003LinearPowerTimesCscReductionRealLogarithmicParts_holds_real :
    rubi04_05_10Rule003LinearPowerTimesCscReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_05_10Rule003LinearPowerTimesCscReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <|
  ⟨by simp [rubi04_05_10Rule003LinearPowerTimesCscReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => chart_holds E rubi04_05_10Rule003LinearPowerTimesCscReduction false⟩

/-- `e=π/2, k=x=0, c=d=f=m=1`: the integrand has derivative `1`. -/
private theorem cosecant_parts_instance_3 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_05_10Rule003LinearPowerTimesCscReductionRealLogarithmicParts
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 2 else if s = "k" ∨ s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_05_10Rule003LinearPowerTimesCscReductionRealLogarithmicParts]
  read_cosecant_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two]

/-- A real logarithm replaces the printed complex exponential. -/
def rubi04_05_10Rule004LinearPowerTimesCscReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_05_10Rule004LinearPowerTimesCscReduction false with
    id := "integration.rubi04_05_10Rule004LinearPowerTimesCscReductionRealLogarithmicParts" }

def rubi04_05_10Rule004LinearPowerTimesCscReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_05_10Rule004LinearPowerTimesCscReductionRealLogarithmicParts_holds_real :
    rubi04_05_10Rule004LinearPowerTimesCscReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_05_10Rule004LinearPowerTimesCscReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <|
  ⟨by simp [rubi04_05_10Rule004LinearPowerTimesCscReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => chart_holds E rubi04_05_10Rule004LinearPowerTimesCscReduction false⟩

/-- `e=π/2, k=x=0, c=d=f=m=1`: the integrand has derivative `1`. -/
private theorem cosecant_parts_instance_4 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_05_10Rule004LinearPowerTimesCscReductionRealLogarithmicParts
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 2 else if s = "k" ∨ s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_05_10Rule004LinearPowerTimesCscReductionRealLogarithmicParts]
  read_cosecant_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two]

end OSR.Rubi
