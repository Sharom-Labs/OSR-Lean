module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules023To092
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.RealRootSigns
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.RealInverseAngleLogParts

@[expose] public section
noncomputable section

/-! # Real parts formulas for an inverse angle over a quadratic square root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealRadicalAngleParts

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def inv (v : Expr) := Expr.pow v (.int (-1))
def sqrt (v : Expr) := Expr.app2 .root v (.int 2)
def x := Expr.var "x"
def c := Expr.var "c"
def d := Expr.var "d"
def e := Expr.var "e"
def b := Expr.var "b"
def z := mul c x
def q := add d (mul e (.pow x (.int 2)))
def k := add (.int 1) (.pow z (.int 2))
def u (cot : Bool) := add (.var "a") (mul b (.app1 .arctan (if cot then inv z else z)))
def speed (cot : Bool) := mul b (if cot then .app1 .neg c else c)
def primitive (recip : Bool) :=
  if recip then sub (.app1 .ln (.app1 .abs x)) (.app1 .ln (add (.int 1) (sqrt k))) else .app1 .arcsinh z
def scale (recip : Bool) := if recip then sqrt d else mul c (sqrt d)
def den (recip : Bool) := if recip then mul x (sqrt q) else sqrt q

def chart (r : CalculusRule) (cot recip : Bool) : CalculusRule :=
  { r with
    shape := .antiderivRec
    body := mul (u cot) (inv (den recip))
    result := div (sub (mul (u cot) (primitive recip)) (mul (speed cot) (.var "I1"))) (scale recip)
    integrals := [("I1", div (primitive recip) k)]
    offCutComplex := []
    description := "Use a real primitive of the square-root kernel and remove the angle from the remainder"
    conditions := [.eq e (mul (.pow c (.int 2)) d)] ++ (if recip then [] else [.ne c (.int 0)]) }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem sqrt_kernel {c d e t : ℝ} (he : e = c^2*d) (hq : √(d+e*t^2) ≠ 0) :
    0 < d ∧ √(d+e*t^2) = √d * √(1+(c*t)^2) := by
  have hr : d+e*t^2 = d * (1+(c*t)^2) := by rw [he]; ring
  have hp : 0 < d+e*t^2 := pos_of_real_sqrt_ne_zero hq
  have hk : 0 < 1+(c*t)^2 := by positivity
  rw [hr] at hp
  have hd := pos_of_mul_pos_left hp hk.le
  exact ⟨hd, by rw [hr, Real.sqrt_mul hd.le]⟩

private theorem derivative_arsinh_kernel (c t : ℝ) :
    HasDerivAt (fun v => Real.arsinh (c*v)) (c * (√(1+(c*t)^2))⁻¹) t := by
  have h := (Real.hasDerivAt_arsinh (c*t)).comp t ((hasDerivAt_id' t).const_mul c)
  exact h.congr_deriv (by simp [mul_comm])

private theorem derivative_reciprocal_root_kernel (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun v => Real.log v - Real.log (1+√(1+(c*v)^2))) (t * √(1+(c*t)^2))⁻¹ t := by
  let R := √(1+(c*t)^2)
  have rPos : 0 < R := by dsimp [R]; positivity
  have rTwo : R^2 = 1+(c*t)^2 := Real.sq_sqrt (by positivity)
  have d := (hasDerivAt_id' t).const_mul c
  have hs := ((d.pow 2).const_add 1).sqrt (show 1+(c*t)^2 ≠ 0 by positivity)
  have hs' : HasDerivAt (fun v => √(1+(c*v)^2)) (c^2*t/R) t :=
    hs.congr_deriv (by dsimp [R]; simp [div_eq_mul_inv]; ring)
  have h := ((hasDerivAt_id' t).log ht).fun_sub ((hs'.const_add 1).log (show 1+R ≠ 0 by positivity))
  refine h.congr_deriv ?_
  change 1/t - (c^2*t/R)/(1+R) = (t*R)⁻¹
  field_simp [ht, rPos.ne', show 1+R ≠ 0 by positivity]
  linear_combination rTwo

private theorem parts {U G Φ : ℝ → ℝ} {t C K S M : ℝ}
    (hU : HasDerivAt U (C / K) t) (hG : HasDerivAt G (S * M) t) (hS : S ≠ 0)
    (hI : HasDerivAt Φ (G t / K) t) :
    HasDerivAt (fun v => (U v * G v - C * Φ v)/S) (U t * M) t := by
  refine (((hU.fun_mul hG).fun_sub (hI.const_mul C)).div_const S).congr_deriv ?_
  field_simp [hS]
  ring

open Lean.Parser.Tactic in
macro "read_radical_angle_parts" loc:(location)? : tactic =>
  `(tactic| simp [chart, primitive, scale, speed, den, u, q, k, z, x, d, e, b, c, inv, sqrt,
    RealRadicalAngleParts.add, RealRadicalAngleParts.sub, RealRadicalAngleParts.mul, RealRadicalAngleParts.div,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.withHeadInterpretation, real_root_two, real_root_defined_two, FieldInterpretation.real,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, Real.log_abs,
    intValue_real_two, intValue_real_neg_one, negative_one, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

set_option hygiene false in
macro "finish_radical_angle_parts" "(" cot:term ")" : tactic => `(tactic| (
  let T v := if $cot then Real.arctan ((env "c" * v)⁻¹) else Real.arctan (env "c" * v)
  let C := if $cot then -env "c" else env "c"
  let R := √(1+(env "c"*t)^2)
  have hT : HasDerivAt T (C / (1 + (env "c" * t)^2)) t := by
    first | exact hasDerivAt_scaled_arctan (env "c") t | exact hasDerivAt_scaled_arccot hz.self_of_nhds
  have hU : HasDerivAt (fun v => env "a" + env "b" * T v) ((env "b" * C) / (1 + (env "c" * t)^2)) t :=
    (hT.const_mul (env "b")).const_add (env "a") |>.congr_deriv (by ring)
  have r0 : R ≠ 0 := by dsimp [R]; positivity
  have d0 := (Real.sqrt_pos.2 hD).ne'
  first
  | have hG := derivative_arsinh_kernel (env "c") t
    have hG' := hG.congr_deriv (show env "c" * R⁻¹ = (env "c" * √(env "d")) * (√(env "d") * R)⁻¹ by
      simp only [mul_inv_rev]; field_simp)
    rw [hQ]
    simpa [T, C, R, mul_neg] using parts hU hG' (mul_ne_zero hc d0) hI
  | have hG := derivative_reciprocal_root_kernel (env "c") ht.self_of_nhds
    have hG' := hG.congr_deriv (show (t*R)⁻¹ = √(env "d") * (t * (√(env "d") * R))⁻¹ by
      simp only [mul_inv_rev]; field_simp)
    rw [hQ]
    simpa [T, C, R, mul_neg] using parts hU hG' d0 hI
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cot recip : Bool)
    (hx : r.x = "x") : (chart r cot recip).HoldsForIntegrandWithPowers
      (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (chart r cot recip).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hx]
  cases cot <;> cases recip <;> intro env he t hF
  all_goals
    read_radical_angle_parts at he hF ⊢
    have hk : ∀ᶠ (v : ℝ) in 𝓝 t, 0 < 1 + (env "c" * v)^2 := .of_forall (fun _ => by positivity)
  case false.false =>
    obtain ⟨he, hc⟩ := he
    obtain ⟨hD, hQ⟩ := sqrt_kernel he hF.2.self_of_nhds
    have r0 := (Real.sqrt_pos.2 hD).ne'
    refine ⟨hk.mono (fun _ h => h.ne'), fun Φ hI => ⟨⟨hD.le, mul_ne_zero hc r0⟩, ?_⟩⟩
    finish_radical_angle_parts (false)
  case false.true =>
    have ht := hF.2.mono fun _ h => left_ne_zero_of_mul h
    obtain ⟨hD, hQ⟩ := sqrt_kernel he (right_ne_zero_of_mul hF.2.self_of_nhds)
    have hp := hk.mono fun _ h => h.le
    have hlog := hk.mono fun v _ => show 0 < 1 + √(1+(env "c"*v)^2) by positivity
    refine ⟨⟨⟨ht, hp, hlog⟩, hk.mono (fun _ h => h.ne')⟩, fun Φ hI => ⟨⟨⟨ht, hp, hlog⟩, hD.le, (Real.sqrt_pos.2 hD).ne'⟩, ?_⟩⟩
    finish_radical_angle_parts (false)
  case true.false =>
    obtain ⟨he, hc⟩ := he
    obtain ⟨hz, _, hn⟩ := hF
    obtain ⟨hD, hQ⟩ := sqrt_kernel he hn.self_of_nhds
    have r0 := (Real.sqrt_pos.2 hD).ne'
    refine ⟨hk.mono (fun _ h => h.ne'), fun Φ hI => ⟨⟨hz, hD.le, mul_ne_zero hc r0⟩, ?_⟩⟩
    finish_radical_angle_parts (true)
  case true.true =>
    obtain ⟨hz, _, hn⟩ := hF
    have ht := hn.mono fun _ h => left_ne_zero_of_mul h
    obtain ⟨hD,hQ⟩ := sqrt_kernel he (right_ne_zero_of_mul hn.self_of_nhds)
    have hp := hk.mono fun _ h => h.le
    have hlog := hk.mono fun v _ => show 0 < 1 + √(1+(env "c"*v)^2) by positivity
    refine ⟨⟨⟨ht, hp, hlog⟩, hk.mono (fun _ h => h.ne')⟩, fun Φ hI => ⟨⟨⟨hz, ht, hp, hlog⟩, hD.le, (Real.sqrt_pos.2 hD).ne'⟩, ?_⟩⟩
    finish_radical_angle_parts (true)

end RealRadicalAngleParts

/-- Use a real primitive of the square-root kernel and remove the angle by parts. -/
def rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedFormRealRadicalParts : CalculusRule :=
  { RealRadicalAngleParts.chart rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm false false with id := "integration.rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedFormRealRadicalParts" }

def rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedFormRealRadicalParts.heads : List HeadSemantics := []

theorem rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedFormRealRadicalParts_holds_real :
    rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedFormRealRadicalParts.HoldsForAllExponentsWithHeads rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedFormRealRadicalParts.heads .real :=
  ⟨by simp [rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedFormRealRadicalParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealRadicalAngleParts.holds E rubi05_03_04Rule023LinearInArctanOverSqrtQuadraticBinomialClosedForm false false rfl⟩

/-- Use a real primitive of the square-root kernel and remove the angle by parts. -/
def rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedFormRealRadicalParts : CalculusRule :=
  { RealRadicalAngleParts.chart rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm true false with id := "integration.rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedFormRealRadicalParts" }

def rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedFormRealRadicalParts.heads : List HeadSemantics := []

theorem rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedFormRealRadicalParts_holds_real :
    rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedFormRealRadicalParts.HoldsForAllExponentsWithHeads rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedFormRealRadicalParts.heads .real :=
  ⟨by simp [rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedFormRealRadicalParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealRadicalAngleParts.holds E rubi05_03_04Rule024LinearInArccotOverSqrtQuadraticBinomialClosedForm true false rfl⟩

/-- Use a real primitive of the square-root kernel and remove the angle by parts. -/
def rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts : CalculusRule :=
  { RealRadicalAngleParts.chart rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm false true with id := "integration.rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts" }

def rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts.heads : List HeadSemantics := []

theorem rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts_holds_real :
    rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts.HoldsForAllExponentsWithHeads rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts.heads .real :=
  ⟨by simp [rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealRadicalAngleParts.holds E rubi05_03_04Rule091LinearInArctanOverProductOfXAndSqrtQuadraticBinomialClosedForm false true rfl⟩

/-- Use a real primitive of the square-root kernel and remove the angle by parts. -/
def rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts : CalculusRule :=
  { RealRadicalAngleParts.chart rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm true true with id := "integration.rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts" }

def rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts.heads : List HeadSemantics := []

theorem rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts_holds_real :
    rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts.HoldsForAllExponentsWithHeads rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts.heads .real :=
  ⟨by simp [rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadicalParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealRadicalAngleParts.holds E rubi05_03_04Rule092LinearInArccotOverProductOfXAndSqrtQuadraticBinomialClosedForm true true rfl⟩

/-- At x=1 with b=c=d=e=1 and a=-π/4 the angle factor has a simple zero. -/
private theorem radical_example (cot recip : Bool) :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ =>
      (Real.arctan (if cot then t⁻¹ else t) - Real.pi/4) *
        (if recip then (t*√(1+t^2))⁻¹ else (√(1+t^2))⁻¹)) v 1 := by
  let s : ℝ := if cot then -1 else 1
  have d := hasDerivAt_id' (1 : ℝ)
  have hR := ((d.pow 2).const_add 1).sqrt (by norm_num)
  have hr0 : √(1+(1:ℝ)^2) ≠ 0 := by positivity
  have hU : HasDerivAt (fun t : ℝ => Real.arctan (if cot then t⁻¹ else t) - Real.pi/4) (s/2) 1 := by
    cases cot
    · have h := (hasDerivAt_scaled_arctan 1 1).sub_const (Real.pi/4)
      norm_num [s] at h ⊢
      exact h
    · have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).sub_const (Real.pi/4)
      norm_num [s] at h ⊢
      exact h
  refine ⟨s/2 * (√(1+(1:ℝ)^2))⁻¹, ?_, ?_⟩
  · cases cot <;> simp [s, hr0]
  · cases recip
    · exact (hU.fun_mul (hR.inv hr0)).congr_deriv (by cases cot <;> simp [Real.arctan_one])
    · exact (hU.fun_mul ((d.fun_mul hR).inv (by simp [hr0]))).congr_deriv
        (by cases cot <;> simp [Real.arctan_one])

end OSR.Rubi
