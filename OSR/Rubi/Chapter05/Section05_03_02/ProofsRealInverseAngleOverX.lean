module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules001To022
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealInverseAngleLogParts

@[expose] public section
noncomputable section

/-! # Lower a real inverse-angle power over x by logarithmic parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealInverseAngleOverX

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def div := Expr.app2 .div
def inv (z : Expr) := Expr.pow z (.int (-1))
def x := Expr.var "x"
def p := Expr.var "p"
def b := Expr.var "b"
def c := Expr.var "c"
def z := mul c x
def u (cot : Bool) := add (.var "a") (mul b (.app1 .arctan (if cot then inv z else z)))
def coefficient (cot : Bool) := mul b (if cot then .app1 .neg c else c)
def kernel := add (.int 1) (.pow z (.int 2))
def logX := Expr.app1 .ln (.app1 .abs x)
def chart (r : CalculusRule) (cot powered : Bool) : CalculusRule :=
  let top := if powered then Expr.pow (u cot) p else u cot
  let lower := if powered then Expr.pow (u cot) (sub p (.int 1)) else .int 1
  let f := if powered then mul p (coefficient cot) else coefficient cot
  { r with
    body := mul top (inv x)
    result := sub (mul top logX) (mul f (.var "I1"))
    integrals := [("I1", mul (div lower kernel) logX)]
    offCutComplex := []
    description := "Integrate by parts with the real primitive log(abs(x)) and lower the angle power"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

open Lean.Parser.Tactic in
macro "read_inverse_angle_over_x" loc:(location)? : tactic =>
  `(tactic| simp [chart, coefficient, kernel, logX, u, z, b, c, inv, x, p,
    RealInverseAngleOverX.add, RealInverseAngleOverX.mul, RealInverseAngleOverX.sub, RealInverseAngleOverX.div,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one,
    Real.log_abs, intValue_real_two, intValue_real_neg_one, negative_one, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

set_option hygiene false in
macro "finish_inverse_angle_over_x" "(" cot:term "," _pow:term ")" : tactic => `(tactic| (
  let T v := if $cot then Real.arctan ((env "c" * v)⁻¹) else Real.arctan (env "c" * v)
  let C := if $cot then -env "c" else env "c"
  have hT : HasDerivAt T (C / (1 + (env "c" * t)^2)) t := by
    first | exact hasDerivAt_scaled_arctan (env "c") t | exact hasDerivAt_scaled_arccot hz.self_of_nhds
  have hU : HasDerivAt (fun v => env "a" + env "b" * T v) ((env "b" * C) / (1 + (env "c" * t)^2)) t :=
    (hT.const_mul (env "b")).const_add (env "a") |>.congr_deriv (by ring)
  have hD := hasDerivAt_id' t
  first
  | have hP := hasDerivAt_real_angle_power hU hu.self_of_nhds
    simpa [T, C, div_one] using inverse_angle_log_parts hP hD hx0.self_of_nhds one_ne_zero hI
  | have hP := hU.congr_deriv (show env "b" * C / (1 + (env "c" * t)^2) =
      (env "b" * C) * (1 + (env "c" * t)^2)⁻¹ by rw [div_eq_mul_inv])
    simpa [T, C, div_one] using inverse_angle_log_parts hP hD hx0.self_of_nhds one_ne_zero hI
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cot powered : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r cot powered).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cot powered).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases cot <;> cases powered <;> intro env _ t hF
  all_goals
    read_inverse_angle_over_x at hF ⊢
    have hk : ∀ᶠ (v : ℝ) in 𝓝 t, 1 + (env "c" * v)^2 ≠ 0 := .of_forall (fun _ => by positivity)
  case false.false =>
    have hx0 := hF
    refine ⟨⟨hk, hx0⟩, fun Φ hI => ⟨hx0, ?_⟩⟩
    finish_inverse_angle_over_x (false, false)
  case false.true =>
    obtain ⟨hu, hx0⟩ := hF
    have hp := hu.mono fun _ h => RealPowerIsDefined.sub_int h 1
    simp only [Int.cast_one, neg_one_mul, mul_one, ← sub_eq_add_neg] at hp
    refine ⟨⟨⟨hp, hk⟩, hx0⟩, fun Φ hI => ⟨⟨hu, hx0⟩, ?_⟩⟩
    finish_inverse_angle_over_x (false, true)
  case true.false =>
    obtain ⟨hz, hx0⟩ := hF
    refine ⟨⟨hk, hx0⟩, fun Φ hI => ⟨⟨hz, hx0⟩, ?_⟩⟩
    finish_inverse_angle_over_x (true, false)
  case true.true =>
    obtain ⟨⟨hz, hu⟩, hx0⟩ := hF
    have hp := hu.mono fun _ h => RealPowerIsDefined.sub_int h 1
    simp only [Int.cast_one, neg_one_mul, mul_one, ← sub_eq_add_neg] at hp
    refine ⟨⟨⟨⟨hz, hp⟩, hk⟩, hx0⟩, fun Φ hI => ⟨⟨⟨hz, hu⟩, hx0⟩, ?_⟩⟩
    finish_inverse_angle_over_x (true, true)

end RealInverseAngleOverX

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_02Rule001LinearInArctanOverXReductionRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverX.chart rubi05_03_02Rule001LinearInArctanOverXReduction false false with id := "integration.rubi05_03_02Rule001LinearInArctanOverXReductionRealLogarithmicParts" }

def rubi05_03_02Rule001LinearInArctanOverXReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_02Rule001LinearInArctanOverXReductionRealLogarithmicParts_holds_real :
    rubi05_03_02Rule001LinearInArctanOverXReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_02Rule001LinearInArctanOverXReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_02Rule001LinearInArctanOverXReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverX.holds E rubi05_03_02Rule001LinearInArctanOverXReduction false false rfl rfl⟩

/-- At x=1 all parameters one (with power 1) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_1_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t)^1 * (t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arctan 1 1).const_add 1
  have h := (h.pow 1).mul ((d).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 0 * (1/2 - z), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_02Rule002LinearInArccotOverXReductionRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverX.chart rubi05_03_02Rule002LinearInArccotOverXReduction true false with id := "integration.rubi05_03_02Rule002LinearInArccotOverXReductionRealLogarithmicParts" }

def rubi05_03_02Rule002LinearInArccotOverXReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_02Rule002LinearInArccotOverXReductionRealLogarithmicParts_holds_real :
    rubi05_03_02Rule002LinearInArccotOverXReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_02Rule002LinearInArccotOverXReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_02Rule002LinearInArccotOverXReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverX.holds E rubi05_03_02Rule002LinearInArccotOverXReduction true false rfl rfl⟩

/-- At x=1 all parameters one (with power 1) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_2_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t⁻¹)^1 * (t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).const_add 1
  have h := (h.pow 1).mul ((d).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 0 * (-1/2 - z), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_02Rule003PowerOfLinearInArctanOverXReductionRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverX.chart rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction false true with id := "integration.rubi05_03_02Rule003PowerOfLinearInArctanOverXReductionRealLogarithmicParts" }

def rubi05_03_02Rule003PowerOfLinearInArctanOverXReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_02Rule003PowerOfLinearInArctanOverXReductionRealLogarithmicParts_holds_real :
    rubi05_03_02Rule003PowerOfLinearInArctanOverXReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_02Rule003PowerOfLinearInArctanOverXReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_02Rule003PowerOfLinearInArctanOverXReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverX.holds E rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction false true rfl rfl⟩

/-- At x=1 all parameters one (with power 2) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_3_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t)^2 * (t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arctan 1 1).const_add 1
  have h := (h.pow 2).mul ((d).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 1 * (2/2 - z), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

/-- Lower the inverse-angle degree with a real logarithmic primitive. -/
def rubi05_03_02Rule004PowerOfLinearInArccotOverXReductionRealLogarithmicParts : CalculusRule :=
  { RealInverseAngleOverX.chart rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction true true with id := "integration.rubi05_03_02Rule004PowerOfLinearInArccotOverXReductionRealLogarithmicParts" }

def rubi05_03_02Rule004PowerOfLinearInArccotOverXReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_02Rule004PowerOfLinearInArccotOverXReductionRealLogarithmicParts_holds_real :
    rubi05_03_02Rule004PowerOfLinearInArccotOverXReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_02Rule004PowerOfLinearInArccotOverXReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_02Rule004PowerOfLinearInArccotOverXReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealInverseAngleOverX.holds E rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction true true rfl rfl⟩

/-- At x=1 all parameters one (with power 2) give a genuinely nonconstant integrand. -/
private theorem inverse_angle_4_instance :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (1 + Real.arctan t⁻¹)^2 * (t)⁻¹) v 1 := by
  let z : ℝ := 1 + Real.pi/4
  have d := hasDerivAt_id' (1 : ℝ)
  have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).const_add 1
  have h := (h.pow 2).mul ((d).inv (by norm_num))
  have hp : 0 < z := by dsimp [z]; positivity
  have hgt : 1 < z := by dsimp [z]; linarith [Real.pi_pos]
  refine ⟨z ^ 1 * (-2/2 - z), mul_ne_zero (pow_ne_zero _ hp.ne') (by linarith), ?_⟩
  convert h using 1
  · funext v; simp
  · norm_num [z, Real.arctan_one]
    ring

end OSR.Rubi
