module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules019To136
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.RealInverseAngleLogParts

@[expose] public section
noncomputable section

/-! # Substitute a real inverse angle while retaining an arbitrary function weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealWeightedAngleCoordinates

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def inv (z : Expr) := Expr.pow z (.int (-1))
def x := Expr.var "x"
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def d := Expr.var "d"
def e := Expr.var "e"
def p := Expr.var "p"
def k := Expr.var "k"
def quadratic := add d (mul e (.pow x (.int 2)))
def angle (cot : Bool) := Expr.app1 .arctan (if cot then inv (mul c x) else mul c x)
def affine (z : Expr) := add a (mul b z)
def weight (poly : Bool) (z : Expr) : Expr :=
  let u := Expr.fn "u" (.args [z])
  if poly then .head ⟨"rubi1", "PolyLog"⟩ (.args [k,u]) else .app1 .ln u

def backAngle (centered : Bool) := if centered then div (sub x a) b else x
def inverse (cot centered : Bool) :=
  let T := Expr.app1 .tan (backAngle centered)
  div (if cot then inv T else T) c

def slope (cot centered : Bool) :=
  let z := if cot then Expr.app1 .neg c else c
  if centered then mul b z else z

def chart (r : CalculusRule) (cot poly centered : Bool) : CalculusRule :=
  let w := if centered then x else affine x
  { r with
    shape := .antiderivSubst
    body := mul (mul (.pow (affine (angle cot)) p) (weight poly x)) (inv quadratic)
    result := div (.var "I1") (mul d (slope cot centered))
    integrals := [("I1", mul (.pow w p) (weight poly (inverse cot centered)))]
    substs := [("I1", if centered then affine (angle cot) else angle cot)]
    offCutComplex := []
    description := "Use the real inverse angle as a coordinate and compose the arbitrary weight with its inverse"
    conditions := [.eq e (mul (.pow c (.int 2)) d), .ne c (.int 0)] ++ (if centered then [.ne b (.int 0)] else []) }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

open Lean.Parser.Tactic in
macro "read_real_weighted_angle" loc:(location)? : tactic =>
  `(tactic| simp [chart, angle, affine, weight, backAngle, inverse, slope, quadratic, inv, x, a, b, c, d, e, p, k,
    RealWeightedAngleCoordinates.add, RealWeightedAngleCoordinates.sub, RealWeightedAngleCoordinates.mul,
    RealWeightedAngleCoordinates.div, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue_real_two, intValue_real_neg_one,
    Function.update, pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, negative_one,
    -mul_eq_zero, -mul_inv_rev, -inv_pow] $[$loc]?)

private theorem coordinate_identity (a b z : ℝ) (hb : b ≠ 0) : (a+b*z-a)/b = z := by field_simp; ring

private theorem cot_arctan_inv (z : ℝ) : Real.cot (Real.arctan z⁻¹) = z := by
  rw [Real.cot_eq_cos_div_sin, ← inv_div (Real.sin _) (Real.cos _), ← Real.tan_eq_sin_div_cos,
    Real.tan_arctan, inv_inv]

private theorem arithmetic (d c x A W C : ℝ) (hc : C ≠ 0) (hd : d ≠ 0) :
    A * W * (d*(1+(c*x)^2))⁻¹ = (d*C)⁻¹ * (A * W * (C / (1+(c*x)^2))) := by
  have hk : 1+(c*x)^2 ≠ 0 := by positivity
  field_simp [hk, hc, hd]

set_option hygiene false in
macro "finish_weighted_angle" "(" cot:term "," centered:term ")" : tactic => `(tactic| (
  let T v := Real.arctan (if $cot then (env "c" * v)⁻¹ else env "c" * v)
  let Z v := env "a" + env "b" * T v
  let y v := if $centered then Z v else T v
  let C := if $cot then -env "c" else env "c"
  let B := if $centered then env "b" * C else C
  refine ⟨y, (fun v => B/(1+(env "c"*v)^2)), (fun _ => (env "d"*B)⁻¹), ?_, ?_, ?_⟩
  · intro v; read_real_weighted_angle <;> rfl
  · intro v z; read_real_weighted_angle <;> simp [B, C, div_eq_mul_inv, mul_comm]
  · intro v hF _
    read_real_weighted_angle at hc hF ⊢
    simp only [y, T, Z, C, B, ite_true, ite_false, Bool.false_eq_true] at *
    have he : env "e" = env "c"^2*env "d" := hc.1
    have hc0 : env "c" ≠ 0 := by tauto
    have hd : env "d" ≠ 0 := by
      intro hd
      apply hF.2
      rw [he, hd]; ring
    have hk : 1+(env "c"*v)^2 ≠ 0 := by positivity
    have hT : HasDerivAt T (C/(1+(env "c"*v)^2)) v := by
      first | exact hasDerivAt_scaled_arctan (env "c") v
            | exact hasDerivAt_scaled_arccot (by tauto : env "c" * v ≠ 0)
    have hy : HasDerivAt y (B/(1+(env "c"*v)^2)) v := by
      first | exact hT
            | exact ((hT.const_mul (env "b")).const_add (env "a")).congr_deriv (by dsimp [B]; ring)
    have hB : B ≠ 0 := by
      simp [B, C, mul_ne_zero, hc0] <;> tauto
    have hDC := mul_ne_zero hd hB
    try rw [coordinate_identity _ _ _ (by tauto : env "b" ≠ 0)]
    have hback : env "c" * v / env "c" = v := by field_simp
    have hcos := (Real.cos_arctan_pos (if $cot then (env "c"*v)⁻¹ else env "c"*v)).ne'
    simp only [ite_true, ite_false, Bool.false_eq_true] at hcos
    simp only [cot_arctan_inv, Real.tan_arctan,
      inv_inv, hback] at *
    have hq : env "d"+env "e"*v^2 = env "d"*(1+(env "c"*v)^2) := by rw [he]; ring
    try have hz : (env "c"*v)⁻¹ ≠ 0 := inv_ne_zero (by tauto)
    refine ⟨hy, ⟨hB, hk⟩, hasDerivAt_const _ _, ?_⟩
    repeat' apply And.intro
    all_goals first
      | exact hDC
      | exact mul_ne_zero hd hc0
      | exact mul_ne_zero hd (mul_ne_zero hc.2.2 hc0)
      | exact hF.1.1
      | exact hF.1.1.2
      | exact hF.1.1.1
      | exact inv_ne_zero hF.1.1.1
      | exact hF.1.2.1
      | exact hF.1.2.2

      | (rw [hq]; exact arithmetic _ _ _ _ _ B hB hd)
      | tauto
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cot poly centered : Bool) (hx : r.x = "x") :
    (chart r cot poly centered).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cot poly centered).body := by
  let L := InterpretationLaws.realWithHeads E
  cases cot <;> cases poly <;> cases centered
  all_goals
    simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hx]
    refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real ?_
    intro env hc
  case false.false.false => finish_weighted_angle (false, false)
  case false.false.true => finish_weighted_angle (false, true)
  case false.true.false => finish_weighted_angle (false, false)
  case false.true.true => finish_weighted_angle (false, true)
  case true.false.false => finish_weighted_angle (true, false)
  case true.false.true => finish_weighted_angle (true, true)
  case true.true.false => finish_weighted_angle (true, false)
  case true.true.true => finish_weighted_angle (true, true)

end RealWeightedAngleCoordinates

/-- Use the inverse angle as a real coordinate without differentiating the weight. -/
def rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate : CalculusRule :=
  { RealWeightedAngleCoordinates.chart rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction false false false with id := "integration.rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate" }

def rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate_holds_real :
    rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedAngleCoordinates.holds E rubi05_03_04Rule129PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction false false false rfl⟩

/-- Use the inverse angle as a real coordinate without differentiating the weight. -/
def rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate : CalculusRule :=
  { RealWeightedAngleCoordinates.chart rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction true false false with id := "integration.rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate" }

def rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate_holds_real :
    rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedAngleCoordinates.holds E rubi05_03_04Rule130PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction true false false rfl⟩

/-- Use the inverse angle as a real coordinate without differentiating the weight. -/
def rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate : CalculusRule :=
  { RealWeightedAngleCoordinates.chart rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction false false true with id := "integration.rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate" }

def rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate_holds_real :
    rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedAngleCoordinates.holds E rubi05_03_04Rule131PowerOfLinearInArctanTimesLogOfFunctionOverQuadraticBinomialReduction false false true rfl⟩

/-- Use the inverse angle as a real coordinate without differentiating the weight. -/
def rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate : CalculusRule :=
  { RealWeightedAngleCoordinates.chart rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction true false true with id := "integration.rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate" }

def rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads : List HeadSemantics := []

theorem rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate_holds_real :
    rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealWeightedAngleCoordinates.holds E rubi05_03_04Rule132PowerOfLinearInArccotTimesLogOfFunctionOverQuadraticBinomialReduction true false true rfl⟩

/-- Use the inverse angle as a real coordinate without differentiating the weight. -/
def rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate : CalculusRule :=
  { RealWeightedAngleCoordinates.chart rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction false true false with id := "integration.rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate" }

def rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads : List HeadSemantics := [OSR.Heads.polyLog]

theorem rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate_holds_real :
    rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads, AllHeadsHaveMeaning, OSR.Heads.polyLog],
    fun E _ => RealWeightedAngleCoordinates.holds E rubi05_03_04Rule133PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction false true false rfl⟩

/-- Use the inverse angle as a real coordinate without differentiating the weight. -/
def rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate : CalculusRule :=
  { RealWeightedAngleCoordinates.chart rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction true true false with id := "integration.rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate" }

def rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads : List HeadSemantics := [OSR.Heads.polyLog]

theorem rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate_holds_real :
    rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads, AllHeadsHaveMeaning, OSR.Heads.polyLog],
    fun E _ => RealWeightedAngleCoordinates.holds E rubi05_03_04Rule134PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction true true false rfl⟩

/-- Use the inverse angle as a real coordinate without differentiating the weight. -/
def rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate : CalculusRule :=
  { RealWeightedAngleCoordinates.chart rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction false true true with id := "integration.rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate" }

def rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads : List HeadSemantics := [OSR.Heads.polyLog]

theorem rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate_holds_real :
    rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads, AllHeadsHaveMeaning, OSR.Heads.polyLog],
    fun E _ => RealWeightedAngleCoordinates.holds E rubi05_03_04Rule135PowerOfLinearInArctanTimesPolylogOfFunctionOverQuadraticBinomialReduction false true true rfl⟩

/-- Use the inverse angle as a real coordinate without differentiating the weight. -/
def rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate : CalculusRule :=
  { RealWeightedAngleCoordinates.chart rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction true true true with id := "integration.rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate" }

def rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads : List HeadSemantics := [OSR.Heads.polyLog]

theorem rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate_holds_real :
    rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.HoldsForAllExponentsWithHeads rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads .real :=
  ⟨by simp [rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReductionRealAngleCoordinate.heads, AllHeadsHaveMeaning, OSR.Heads.polyLog],
    fun E _ => RealWeightedAngleCoordinates.holds E rubi05_03_04Rule136PowerOfLinearInArccotTimesPolylogOfFunctionOverQuadraticBinomialReduction true true true rfl⟩

/-- With a=b=c=d=e=p=1 and weight log x, the input has a simple zero at x=1. -/
private theorem weighted_angle_example (cot : Bool) :
    HasDerivAt (fun t : ℝ => (1+Real.arctan (if cot then t⁻¹ else t)) * Real.log t * (1+t^2)⁻¹)
      ((1+Real.pi/4)/2) 1 := by
  let s : ℝ := if cot then -1 else 1
  have d := hasDerivAt_id' (1 : ℝ)
  have hU : HasDerivAt (fun t : ℝ => 1+Real.arctan (if cot then t⁻¹ else t)) (s/2) 1 := by
    cases cot
    · have h := (hasDerivAt_scaled_arctan 1 1).const_add 1
      norm_num [s] at h ⊢
      exact h
    · have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).const_add 1
      norm_num [s] at h ⊢
      exact h
  have h := (hU.fun_mul (d.log (by norm_num))).fun_mul (((d.pow 2).const_add 1).inv (by norm_num))
  exact h.congr_deriv (by cases cot <;> norm_num [Real.arctan_one, div_eq_mul_inv])

/-- The same weight is obtained with k=1 and u(x)=1-x⁻¹ on x>0. -/
private theorem polylog_weight_example {t : ℝ} (ht : 0 < t) :
    OSR.Heads.realPolyLog 1 (1-t⁻¹) = Real.log t := by
  rw [OSR.Heads.realPolyLog_one (by have := inv_pos.mpr ht; linarith), sub_sub_cancel, Real.log_inv, neg_neg]

end OSR.Rubi
