module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules003To016
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules005To008
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.Toolkit.RealInverseAngleLogParts

@[expose] public section
noncomputable section

/-! # Real logarithmic parts for linear, square, and cube inverse-angle numerators -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealInverseAngleOverAffine

inductive Degree where | linear | square | cube

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def div := Expr.app2 .div
def inv (z : Expr) := Expr.pow z (.int (-1))
def x := Expr.var "x"
def b := Expr.var "b"
def c := Expr.var "c"
def e := Expr.var "e"
def z := mul c x
def u (cot : Bool) := add (.var "a") (mul b (.app1 .arctan (if cot then inv z else z)))
def coefficient (cot : Bool) := mul b (if cot then .app1 .neg c else c)
def kernel := add (.int 1) (.pow z (.int 2))
def den := add (.var "d") (mul e x)
def logDen := Expr.app1 .ln (.app1 .abs den)
def top (u : Expr) : Degree → Expr
  | .linear => u
  | .square => .pow u (.int 2)
  | .cube => .pow u (.int 3)
def lower (u : Expr) : Degree → Expr
  | .linear => .int 1
  | .square => u
  | .cube => .pow u (.int 2)
def factor (c : Expr) : Degree → Expr
  | .linear => c
  | .square => mul (.int 2) c
  | .cube => mul (.int 3) c

def chart (r : CalculusRule) (cot : Bool) (degree : Degree) : CalculusRule :=
  let w := top (u cot) degree
  { r with
    shape := .antiderivRec
    body := mul w (inv den)
    result := div (sub (mul w logDen) (mul (factor (coefficient cot) degree) (.var "I1"))) e
    integrals := [("I1", mul (div (lower (u cot) degree) kernel) logDen)]
    offCutComplex := []
    description := "Lower the angle degree by parts using the real logarithm of the affine denominator"
    conditions := [.ne e (.int 0)] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

open Lean.Parser.Tactic in
macro "read_inverse_angle_affine" loc:(location)? : tactic =>
  `(tactic| simp [chart, coefficient, kernel, logDen, den, u, z, b, c, e, inv, x, top, lower, factor,
    RealInverseAngleOverAffine.add, RealInverseAngleOverAffine.mul, RealInverseAngleOverAffine.sub, RealInverseAngleOverAffine.div,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_ofNat, Real.rpow_neg_one, Real.log_abs, intValue_real_two, intValue_real_neg_one,
    intValue_real_three, negative_one, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

set_option hygiene false in
macro "finish_inverse_angle_affine" "(" cot:term "," n:term ")" : tactic => `(tactic| (
  let T v := if $cot then Real.arctan ((env "c" * v)⁻¹) else Real.arctan (env "c" * v)
  let C := if $cot then -env "c" else env "c"
  let K := 1 + (env "c" * t)^2
  let U v := env "a" + env "b" * T v
  let D v := env "d" + env "e" * v
  have hT : HasDerivAt T (C / K) t := by
    first | exact hasDerivAt_scaled_arctan (env "c") t | exact hasDerivAt_scaled_arccot hz.self_of_nhds
  have hU : HasDerivAt U ((env "b" * C) / K) t :=
    (hT.const_mul (env "b")).const_add (env "a") |>.congr_deriv (by ring)
  have hD : HasDerivAt D (env "e") t := by
    simpa [D] using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have hP : HasDerivAt (fun v => U v ^ ($n : ℕ)) (($n * (env "b" * C)) * (U t ^ (($n : ℕ)-1) / K)) t :=
    (hU.pow $n).congr_deriv (by ring)
  have deriv := inverse_angle_log_parts hP hD hd.self_of_nhds he
    (by simpa [U, T, K, D] using hI)
  simpa [U, T, C, D, mul_neg, div_eq_mul_inv] using deriv
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cot : Bool) (degree : Degree)
    (hx : r.x = "x") :
    (chart r cot degree).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cot degree).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hx]
  cases cot <;> cases degree <;> intro env he t hF
  all_goals
    read_inverse_angle_affine at he hF ⊢
    have hk : ∀ᶠ (v : ℝ) in 𝓝 t, 1 + (env "c" * v)^2 ≠ 0 := .of_forall (fun _ => by positivity)
  case false.linear =>
    have hd := hF
    refine ⟨⟨hk, hd⟩, fun Φ hI => ⟨⟨hd, he⟩, ?_⟩⟩
    finish_inverse_angle_affine (false, 1)
  case false.square =>
    have hd := hF
    refine ⟨⟨hk, hd⟩, fun Φ hI => ⟨⟨hd, he⟩, ?_⟩⟩
    finish_inverse_angle_affine (false, 2)
  case false.cube =>
    have hd := hF
    refine ⟨⟨hk, hd⟩, fun Φ hI => ⟨⟨hd, he⟩, ?_⟩⟩
    finish_inverse_angle_affine (false, 3)
  case true.linear =>
    obtain ⟨hz, hd⟩ := hF
    refine ⟨⟨hk, hd⟩, fun Φ hI => ⟨⟨⟨hz, hd⟩, he⟩, ?_⟩⟩
    finish_inverse_angle_affine (true, 1)
  case true.square =>
    obtain ⟨hz, hd⟩ := hF
    refine ⟨⟨⟨hz, hk⟩, hd⟩, fun Φ hI => ⟨⟨⟨hz, hd⟩, he⟩, ?_⟩⟩
    finish_inverse_angle_affine (true, 2)
  case true.cube =>
    obtain ⟨hz, hd⟩ := hF
    refine ⟨⟨⟨hz, hk⟩, hd⟩, fun Φ hI => ⟨⟨⟨hz, hd⟩, he⟩, ?_⟩⟩
    finish_inverse_angle_affine (true, 3)

end RealInverseAngleOverAffine

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_03Rule003LinearInArctanOverLinearReductionRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverAffine.chart rubi05_03_03Rule003LinearInArctanOverLinearReduction false .linear with id := "integration.rubi05_03_03Rule003LinearInArctanOverLinearReductionRealLogarithmicParts" }

def rubi05_03_03Rule003LinearInArctanOverLinearReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_03Rule003LinearInArctanOverLinearReductionRealLogarithmicParts_holds_real :
    rubi05_03_03Rule003LinearInArctanOverLinearReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_03Rule003LinearInArctanOverLinearReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_03Rule003LinearInArctanOverLinearReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverAffine.holds E rubi05_03_03Rule003LinearInArctanOverLinearReduction false .linear rfl⟩

/-- At x=1 all parameters one (with power 1) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_3_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t)^1 * (1+t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arctan 1 1).const_add 1
  have h := (h.pow 1).mul ((d.const_add 1).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hlt : z < 2 := by dsimp [z]; linarith [Real.pi_lt_four]
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 0 * ((1 - z)/4), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_03Rule004LinearInArccotOverLinearReductionRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverAffine.chart rubi05_03_03Rule004LinearInArccotOverLinearReduction true .linear with id := "integration.rubi05_03_03Rule004LinearInArccotOverLinearReductionRealLogarithmicParts" }

def rubi05_03_03Rule004LinearInArccotOverLinearReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_03Rule004LinearInArccotOverLinearReductionRealLogarithmicParts_holds_real :
    rubi05_03_03Rule004LinearInArccotOverLinearReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_03Rule004LinearInArccotOverLinearReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_03Rule004LinearInArccotOverLinearReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverAffine.holds E rubi05_03_03Rule004LinearInArccotOverLinearReduction true .linear rfl⟩

/-- At x=1 all parameters one (with power 1) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_4_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t⁻¹)^1 * (1+t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).const_add 1
  have h := (h.pow 1).mul ((d.const_add 1).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hlt : z < 2 := by dsimp [z]; linarith [Real.pi_lt_four]
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 0 * ((-1 - z)/4), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedFormRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverAffine.chart rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm false .square with id := "integration.rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedFormRealLogarithmicParts" }

def rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedFormRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedFormRealLogarithmicParts_holds_real :
    rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedFormRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedFormRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedFormRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverAffine.holds E rubi05_03_03Rule005SquareOfLinearInArctanOverLinearClosedForm false .square rfl⟩

/-- At x=1 all parameters one (with power 2) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_5_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t)^2 * (1+t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arctan 1 1).const_add 1
  have h := (h.pow 2).mul ((d.const_add 1).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hlt : z < 2 := by dsimp [z]; linarith [Real.pi_lt_four]
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 1 * ((2 - z)/4), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedFormRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverAffine.chart rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm true .square with id := "integration.rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedFormRealLogarithmicParts" }

def rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedFormRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedFormRealLogarithmicParts_holds_real :
    rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedFormRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedFormRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedFormRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverAffine.holds E rubi05_03_03Rule006SquareOfLinearInArccotOverLinearClosedForm true .square rfl⟩

/-- At x=1 all parameters one (with power 2) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_6_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t⁻¹)^2 * (1+t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).const_add 1
  have h := (h.pow 2).mul ((d.const_add 1).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hlt : z < 2 := by dsimp [z]; linarith [Real.pi_lt_four]
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 1 * ((-2 - z)/4), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedFormRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverAffine.chart rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm false .cube with id := "integration.rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedFormRealLogarithmicParts" }

def rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedFormRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedFormRealLogarithmicParts_holds_real :
    rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedFormRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedFormRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedFormRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverAffine.holds E rubi05_03_03Rule007CubeOfLinearInArctanOverLinearClosedForm false .cube rfl⟩

/-- At x=1 all parameters one (with power 3) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_7_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t)^3 * (1+t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arctan 1 1).const_add 1
  have h := (h.pow 3).mul ((d.const_add 1).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hlt : z < 2 := by dsimp [z]; linarith [Real.pi_lt_four]
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 2 * ((3 - z)/4), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedFormRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverAffine.chart rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm true .cube with id := "integration.rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedFormRealLogarithmicParts" }

def rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedFormRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedFormRealLogarithmicParts_holds_real :
    rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedFormRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedFormRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedFormRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverAffine.holds E rubi05_03_03Rule008CubeOfLinearInArccotOverLinearClosedForm true .cube rfl⟩

/-- At x=1 all parameters one (with power 3) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_8_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t⁻¹)^3 * (1+t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).const_add 1
  have h := (h.pow 3).mul ((d.const_add 1).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hlt : z < 2 := by dsimp [z]; linarith [Real.pi_lt_four]
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 2 * ((-3 - z)/4), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

end OSR.Rubi
