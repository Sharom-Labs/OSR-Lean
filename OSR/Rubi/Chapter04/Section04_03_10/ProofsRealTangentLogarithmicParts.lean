module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Real logarithmic integration by parts for affine-weighted tangents -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealTangentLogParts

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def inv (u : Expr) := Expr.pow u (.int (-1))
def sq (u : Expr) := Expr.pow u (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def f := Expr.var "f"
def m := Expr.var "m"
def d := Expr.var "d"
def x := Expr.var "x"
def phase (shifted : Bool) : Expr := if shifted then
  add (.var "e") (mul (.var "k") (.const .pi)) else .var "e"
def angle (shifted : Bool) := add (phase shifted) (mul f x)
def tan (shifted : Bool) := Expr.app1 .tan (angle shifted)
def logAbs (u : Expr) := Expr.app1 .ln (.app1 .abs u)
def affine := add (.var "c") (mul d x)
def projection (shifted : Bool) := add (mul a (.app1 .cos (angle shifted))) (mul b (.app1 .sin (angle shifted)))

def primitive (shifted quotient : Bool) : Expr := if quotient then
  mul (add (mul a x) (mul (mul b (inv f)) (logAbs (projection shifted)))) (inv (add (sq a) (sq b)))
  else mul (inv f) (.app1 .neg (logAbs (.app1 .cos (angle shifted))))

def chart (r : CalculusRule) (shifted quotient : Bool) : CalculusRule :=
  let j := primitive shifted quotient
  { r with
    shape := .antiderivRec
    x := "x"
    body := mul (.pow affine m) (if quotient then inv (add a (mul b (tan shifted))) else tan shifted)
    result := sub (mul (.pow affine m) j) (mul (mul d m) (.var "I1"))
    integrals := [("I1", mul (.pow affine (sub m (.int 1))) j)]
    independent := (if quotient then ["a", "b"] else []) ++ (if shifted then ["k"] else []) ++ ["c", "d", "e", "f", "m"]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Integration by parts with a real logarithmic tangent primitive"
    conditions := [.ne f (.int 0)] }

private theorem log_cos_primitive {e f x : ℝ} (hf : f ≠ 0) (hc : Real.cos (e + f * x) ≠ 0) :
    HasDerivAt (fun y => f⁻¹ * -Real.log (Real.cos (e + f * y))) (Real.tan (e + f * x)) x := by
  have hz := ((hasDerivAt_id' x).const_mul f).const_add e
  refine ((hz.cos.log hc).neg.const_mul f⁻¹).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hf, hc]

private theorem projection_value {a b z : ℝ} (hc : Real.cos z ≠ 0) :
    a * Real.cos z + b * Real.sin z = (a + b * Real.tan z) * Real.cos z := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp

private theorem log_projection_primitive {a b e f x : ℝ} (hf : f ≠ 0)
    (hc : Real.cos (e + f * x) ≠ 0) (hu : a + b * Real.tan (e + f * x) ≠ 0) :
    let p := fun y => a * Real.cos (e + f * y) + b * Real.sin (e + f * y)
    HasDerivAt (fun y => (a * y + b * f⁻¹ * Real.log (p y)) * (a ^ 2 + b ^ 2)⁻¹)
      (a + b * Real.tan (e + f * x))⁻¹ x := by
  intro p
  have hp : p x ≠ 0 := by dsimp [p]; rw [projection_value hc]; exact mul_ne_zero hu hc
  have hs : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h
    have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg a]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [p, ha, hb] at hp
  have hz := ((hasDerivAt_id' x).const_mul f).const_add e
  have hd := ((hz.cos.const_mul a).fun_add (hz.sin.const_mul b)).log hp
  refine ((((hasDerivAt_id' x).const_mul a).fun_add (hd.const_mul (b * f⁻¹))).mul_const _).congr_deriv ?_
  change (a * 1 + b * f⁻¹ * ((a * (-Real.sin (e + f * x) * (f * 1)) +
      b * (Real.cos (e + f * x) * (f * 1))) / p x)) * (a ^ 2 + b ^ 2)⁻¹ = _
  rw [show p x = (a + b * Real.tan (e + f * x)) * Real.cos (e + f * x) from projection_value hc]
  rw [Real.tan_eq_sin_div_cos] at hu ⊢
  field_simp [hf, hc, hu, hs]
  ring
  field_simp [show a * Real.cos (e + f * x) + b * Real.sin (e + f * x) ≠ 0 from hp]
  ring

open Lean.Parser.Tactic in
local macro "read_log_parts" loc:(location)? : tactic =>
  `(tactic| simp [chart, primitive, projection, tan, angle, phase, affine, logAbs,
    RealTangentLogParts.add, RealTangentLogParts.sub, RealTangentLogParts.mul, RealTangentLogParts.inv,
    RealTangentLogParts.sq, RealTangentLogParts.a, RealTangentLogParts.b, RealTangentLogParts.f,
    RealTangentLogParts.m, RealTangentLogParts.d, RealTangentLogParts.x, ConditionHoldsWithPowers, assignmentWithIntegralValues,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, Real.log_abs,
    Real.rpow_neg_one, Real.rpow_two, intValue_real_neg_one, intValue_real_two] $[$loc]?)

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

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (shifted quotient : Bool) :
    (chart r shifted quotient).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r shifted quotient).body := by
  cases shifted <;> cases quotient <;> (intro env hf x hF; read_log_parts at hf hF ⊢)
  all_goals
    generalize env "e" + env "k" * Real.pi = e at *
    simp only [sub_eq_add_neg] at *
    have hw := hF.1
    have hw' : ∀ᶠ v in 𝓝 x, RealPowerIsDefined (env "c" + env "d" * v) (env "m" + -1) := hw.mono fun v hv => by
      have h := PowerDerivativeLaws.real.defined_add_int (-1) hv
      simpa [PowerExtension.real, RealPowerIsDefined, Int.cast_neg, Int.cast_one, sub_eq_add_neg] using h
  case false.false | true.false =>
    have hC := hF.2
    refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp [hw', hf, hC]
    · simp [hw, hf, hC]
    · simpa [sub_eq_add_neg, mul_neg] using
        weight_parts hw.self_of_nhds (log_cos_primitive hf hC.self_of_nhds)
          (by simpa [sub_eq_add_neg, mul_neg] using hΦ)
  case false.true | true.true =>
    have hC := hF.2.1
    have hU := hF.2.2.mono fun _ h => h.elim id RealPowerIsDefined.ne_zero
    have hp := (hC.and hU).mono fun _ ⟨hc, hu⟩ => (projection_value hc).symm ▸ mul_ne_zero hu hc
    have hs : env "a" ^ 2 + env "b" ^ 2 ≠ 0 := by
      intro he
      have h1 : env "a" = 0 := by nlinarith [sq_nonneg (env "b"), sq_nonneg (env "a")]
      have h2 : env "b" = 0 := by nlinarith [sq_nonneg (env "a"), sq_nonneg (env "b")]
      have h := hU.self_of_nhds
      simp [h1, h2] at h
    refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp [hw', hf, hp, hs]
    · simp [hw, hf, hp, hs]
    · simpa [sub_eq_add_neg] using weight_parts hw.self_of_nhds (log_projection_primitive hf hC.self_of_nhds hU.self_of_nhds)
        (by simpa [sub_eq_add_neg] using hΦ)

private theorem logarithmic_parts_instance (r : CalculusRule) (shifted quotient : Bool) :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" ∨ s = "k" ∨ s = "x" then 0 else if s = "d" then 2 else 1
    let v := chart r shifted quotient
    (∀ c ∈ v.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env v.body := by
  cases shifted <;> cases quotient <;> (read_log_parts; norm_num [RealPowerIsDefined])

/-- Both sample integrands have derivative 1 at the origin, so neither is constant. -/
private theorem logarithmic_parts_sample_nonconstant :
    HasDerivAt (fun x : ℝ => (1 + 2 * x) * Real.tan x) 1 0 ∧
    HasDerivAt (fun x : ℝ => (1 + 2 * x) * (1 + Real.tan x)⁻¹) 1 0 := by
  have hW := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1
  have hT := Real.hasDerivAt_tan (x := 0) (by simp)
  refine ⟨(hW.fun_mul hT).congr_deriv ?_, ?_⟩
  · norm_num
  · have hI := (hT.const_add 1).inv (by simp)
    exact (hW.fun_mul hI).congr_deriv (by norm_num)

end RealTangentLogParts

open RealTangentLogParts

/-- Use integration by parts with a real logarithmic primitive. -/
def rubi04_03_10Rule001LinearPowerTimesTanReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_03_10Rule001LinearPowerTimesTanReduction true false with
    id := "integration.rubi04_03_10Rule001LinearPowerTimesTanReductionRealLogarithmicParts" }

def rubi04_03_10Rule001LinearPowerTimesTanReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_03_10Rule001LinearPowerTimesTanReductionRealLogarithmicParts_holds_real :
    rubi04_03_10Rule001LinearPowerTimesTanReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule001LinearPowerTimesTanReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule001LinearPowerTimesTanReductionRealLogarithmicParts.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule001LinearPowerTimesTanReduction true false

/-- Use integration by parts with a real logarithmic primitive. -/
def rubi04_03_10Rule002LinearPowerTimesTanReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_03_10Rule002LinearPowerTimesTanReduction true false with
    id := "integration.rubi04_03_10Rule002LinearPowerTimesTanReductionRealLogarithmicParts" }

def rubi04_03_10Rule002LinearPowerTimesTanReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_03_10Rule002LinearPowerTimesTanReductionRealLogarithmicParts_holds_real :
    rubi04_03_10Rule002LinearPowerTimesTanReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule002LinearPowerTimesTanReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule002LinearPowerTimesTanReductionRealLogarithmicParts.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule002LinearPowerTimesTanReduction true false

/-- Use integration by parts with a real logarithmic primitive. -/
def rubi04_03_10Rule003LinearPowerTimesTanReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_03_10Rule003LinearPowerTimesTanReduction false false with
    id := "integration.rubi04_03_10Rule003LinearPowerTimesTanReductionRealLogarithmicParts" }

def rubi04_03_10Rule003LinearPowerTimesTanReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_03_10Rule003LinearPowerTimesTanReductionRealLogarithmicParts_holds_real :
    rubi04_03_10Rule003LinearPowerTimesTanReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule003LinearPowerTimesTanReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule003LinearPowerTimesTanReductionRealLogarithmicParts.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule003LinearPowerTimesTanReduction false false

/-- Use integration by parts with a real logarithmic primitive. -/
def rubi04_03_10Rule004LinearPowerTimesTanReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_03_10Rule004LinearPowerTimesTanReduction false false with
    id := "integration.rubi04_03_10Rule004LinearPowerTimesTanReductionRealLogarithmicParts" }

def rubi04_03_10Rule004LinearPowerTimesTanReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_03_10Rule004LinearPowerTimesTanReductionRealLogarithmicParts_holds_real :
    rubi04_03_10Rule004LinearPowerTimesTanReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule004LinearPowerTimesTanReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule004LinearPowerTimesTanReductionRealLogarithmicParts.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule004LinearPowerTimesTanReduction false false

/-- Use integration by parts with a real logarithmic primitive. -/
def rubi04_03_10Rule017LinearPowerOverLinearInTanReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_03_10Rule017LinearPowerOverLinearInTanReduction true true with
    id := "integration.rubi04_03_10Rule017LinearPowerOverLinearInTanReductionRealLogarithmicParts" }

def rubi04_03_10Rule017LinearPowerOverLinearInTanReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_03_10Rule017LinearPowerOverLinearInTanReductionRealLogarithmicParts_holds_real :
    rubi04_03_10Rule017LinearPowerOverLinearInTanReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule017LinearPowerOverLinearInTanReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule017LinearPowerOverLinearInTanReductionRealLogarithmicParts.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule017LinearPowerOverLinearInTanReduction true true

/-- Use integration by parts with a real logarithmic primitive. -/
def rubi04_03_10Rule018LinearPowerOverLinearInTanReductionRealLogarithmicParts : CalculusRule :=
  { chart rubi04_03_10Rule018LinearPowerOverLinearInTanReduction false true with
    id := "integration.rubi04_03_10Rule018LinearPowerOverLinearInTanReductionRealLogarithmicParts" }

def rubi04_03_10Rule018LinearPowerOverLinearInTanReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi04_03_10Rule018LinearPowerOverLinearInTanReductionRealLogarithmicParts_holds_real :
    rubi04_03_10Rule018LinearPowerOverLinearInTanReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi04_03_10Rule018LinearPowerOverLinearInTanReductionRealLogarithmicParts.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule018LinearPowerOverLinearInTanReductionRealLogarithmicParts.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule018LinearPowerOverLinearInTanReduction false true


end OSR.Rubi
