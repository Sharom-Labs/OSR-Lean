module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealInverseAngleLogParts

@[expose] public section
noncomputable section

/-! # Use real logarithms for quadratic and reciprocal-quadratic kernels -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealQuadraticKernelAngleParts

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def inv (z : Expr) := Expr.pow z (.int (-1))
def logAbs (z : Expr) := Expr.app1 .ln (.app1 .abs z)
def x := Expr.var "x"
def d := Expr.var "d"
def e := Expr.var "e"
def p := Expr.var "p"
def b := Expr.var "b"
def c := Expr.var "c"
def cx := mul c x
def q := add d (mul e (.pow x (.int 2)))
def u (cot : Bool) := add (.var "a") (mul b (.app1 .arctan (if cot then inv cx else cx)))
def speed (cot : Bool) := mul p (mul b (if cot then .app1 .neg c else c))
def primitive (recip : Bool) := if recip then sub (logAbs x) (div (logAbs q) (.int 2)) else logAbs q
def scale (recip : Bool) := if recip then d else mul (.int 2) e
def body (top : Expr) (recip : Bool) :=
  if recip then mul top (inv (mul x q)) else mul (mul x top) (inv q)
def chart (r : CalculusRule) (cot recip : Bool) : CalculusRule :=
  let w := Expr.pow (u cot) p
  let lower := Expr.pow (u cot) (sub p (.int 1))
  let kernel := add (.int 1) (.pow cx (.int 2))
  { r with
    body := body w recip
    result := div (sub (mul w (primitive recip)) (mul (speed cot) (.var "I1"))) (scale recip)
    integrals := [("I1", mul (div lower kernel) (primitive recip))]
    offCutComplex := []
    description := "Lower the angle power by integration by parts with a real logarithmic kernel"
    conditions := [.ne (if recip then d else e) (.int 0)] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem kernel_log_derivative {d e t : ℝ} (hq : d + e*t^2 ≠ 0) :
    HasDerivAt (fun v => Real.log (d+e*v^2)) ((2*e) * (t * (d+e*t^2)⁻¹)) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul e).const_add d
  exact (h.log hq).congr_deriv (by simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring)

private theorem kernel_recip_log_derivative {d e t : ℝ} (ht : t ≠ 0) (hq : d + e*t^2 ≠ 0) :
    HasDerivAt (fun v => Real.log v - Real.log (d+e*v^2)/2) (d * (t*(d+e*t^2))⁻¹) t := by
  refine (((hasDerivAt_id' t).log ht).fun_sub ((kernel_log_derivative hq).div_const (2 : ℝ))).congr_deriv ?_
  simp only [mul_inv_rev]
  field_simp [ht, hq]
  ring_nf
  field_simp [show t^2*e+d ≠ 0 by rwa [add_comm, mul_comm (t^2) e]]
  ring

private theorem parts {U G Φ : ℝ → ℝ} {t C K M k p : ℝ}
    (hU : HasDerivAt U (C / K) t) (hu : RealPowerIsDefined (U t) p)
    (hG : HasDerivAt G (k * M) t) (hk : k ≠ 0)
    (hI : HasDerivAt Φ ((U t ^ (p-1) / K) * G t) t) :
    HasDerivAt (fun v => (U v ^ p * G v - p * C * Φ v)/k) (U t ^ p * M) t := by
  have hP := hasDerivAt_real_angle_power hU hu
  refine (((hP.fun_mul hG).fun_sub (hI.const_mul (p*C))).div_const k).congr_deriv ?_
  field_simp [hk]
  ring

open Lean.Parser.Tactic in
macro "read_quadratic_angle_parts" loc:(location)? : tactic =>
  `(tactic| simp [chart, body, primitive, scale, speed, u, q, cx, x, d, e, p, b, c, inv, logAbs,
    RealQuadraticKernelAngleParts.add, RealQuadraticKernelAngleParts.sub,
    RealQuadraticKernelAngleParts.mul, RealQuadraticKernelAngleParts.div, ConditionHoldsWithPowers,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one,
    Real.log_abs, intValue_real_two, intValue_real_neg_one, negative_one, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

set_option hygiene false in
macro "finish_quadratic_angle_parts" "(" cot:term "," _recip:term ")" : tactic => `(tactic| (
  let T v := if $cot then Real.arctan ((env "c" * v)⁻¹) else Real.arctan (env "c" * v)
  let C := if $cot then -env "c" else env "c"
  have hT : HasDerivAt T (C / (1 + (env "c" * t)^2)) t := by
    first | exact hasDerivAt_scaled_arctan (env "c") t | exact hasDerivAt_scaled_arccot hz.self_of_nhds
  have hU : HasDerivAt (fun v => env "a" + env "b" * T v) ((env "b" * C) / (1 + (env "c" * t)^2)) t :=
    (hT.const_mul (env "b")).const_add (env "a") |>.congr_deriv (by ring)
  first
  | have hh := parts hU hu.self_of_nhds (kernel_log_derivative hq.self_of_nhds) (mul_ne_zero (by norm_num) hslope) hI
    simpa [T, C, mul_neg, mul_assoc, mul_left_comm, mul_comm] using hh
  | have hh := parts hU hu.self_of_nhds (kernel_recip_log_derivative ht.self_of_nhds hq.self_of_nhds) hslope hI
    simpa [T, C, mul_neg] using hh
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cot recip : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r cot recip).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cot recip).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases cot <;> cases recip <;> intro env hslope t hF
  all_goals
    read_quadratic_angle_parts at hslope hF ⊢
    have hk : ∀ᶠ (v : ℝ) in 𝓝 t, 1 + (env "c" * v)^2 ≠ 0 := .of_forall (fun _ => by positivity)
  case false.false =>
    obtain ⟨hu, hq⟩ := hF
    have hp := hu.mono fun _ h => RealPowerIsDefined.sub_int h 1
    simp only [Int.cast_one, neg_one_mul, mul_one, ← sub_eq_add_neg] at hp
    refine ⟨⟨⟨hp, hk⟩, hq⟩, fun Φ hI => ⟨⟨⟨hu, hq⟩, by positivity⟩, ?_⟩⟩
    finish_quadratic_angle_parts (false, false)
  case false.true =>
    obtain ⟨hu, hn⟩ := hF
    have ht := hn.mono fun _ h => left_ne_zero_of_mul h
    have hq := hn.mono fun _ h => right_ne_zero_of_mul h
    have hp := hu.mono fun _ h => RealPowerIsDefined.sub_int h 1
    simp only [Int.cast_one, neg_one_mul, mul_one, ← sub_eq_add_neg] at hp
    refine ⟨⟨⟨hp, hk⟩, ht, hq⟩, fun Φ hI => ⟨⟨⟨hu, ht, hq⟩, hslope⟩, ?_⟩⟩
    finish_quadratic_angle_parts (false, true)
  case true.false =>
    obtain ⟨⟨hz, hu⟩, hq⟩ := hF
    have hp := hu.mono fun _ h => RealPowerIsDefined.sub_int h 1
    simp only [Int.cast_one, neg_one_mul, mul_one, ← sub_eq_add_neg] at hp
    refine ⟨⟨⟨⟨hz, hp⟩, hk⟩, hq⟩, fun Φ hI => ⟨⟨⟨⟨hz, hu⟩, hq⟩, by positivity⟩, ?_⟩⟩
    finish_quadratic_angle_parts (true, false)
  case true.true =>
    obtain ⟨⟨hz, hu⟩, hn⟩ := hF
    have ht := hn.mono fun _ h => left_ne_zero_of_mul h
    have hq := hn.mono fun _ h => right_ne_zero_of_mul h
    have hp := hu.mono fun _ h => RealPowerIsDefined.sub_int h 1
    simp only [Int.cast_one, neg_one_mul, mul_one, ← sub_eq_add_neg] at hp
    refine ⟨⟨⟨⟨hz, hp⟩, hk⟩, ht, hq⟩, fun Φ hI => ⟨⟨⟨⟨hz, hu⟩, ht, hq⟩, hslope⟩, ?_⟩⟩
    finish_quadratic_angle_parts (true, true)

end RealQuadraticKernelAngleParts

/-- Use a real logarithmic primitive and lower the inverse-angle power by parts. -/
def rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionRealLogarithmicParts : CalculusRule :=
  { RealQuadraticKernelAngleParts.chart rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction false false with id := "integration.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionRealLogarithmicParts" }

def rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionRealLogarithmicParts_holds_real :
    rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealQuadraticKernelAngleParts.holds E rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction false false rfl rfl⟩

/-- Use a real logarithmic primitive and lower the inverse-angle power by parts. -/
def rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionRealLogarithmicParts : CalculusRule :=
  { RealQuadraticKernelAngleParts.chart rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction true false with id := "integration.rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionRealLogarithmicParts" }

def rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionRealLogarithmicParts_holds_real :
    rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealQuadraticKernelAngleParts.holds E rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction true false rfl rfl⟩

/-- Use a real logarithmic primitive and lower the inverse-angle power by parts. -/
def rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts : CalculusRule :=
  { RealQuadraticKernelAngleParts.chart rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction false true with id := "integration.rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts" }

def rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts_holds_real :
    rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealQuadraticKernelAngleParts.holds E rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction false true rfl rfl⟩

/-- Use a real logarithmic primitive and lower the inverse-angle power by parts. -/
def rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts : CalculusRule :=
  { RealQuadraticKernelAngleParts.chart rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction true true with id := "integration.rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts" }

def rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts.heads : List HeadSemantics := []

theorem rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts_holds_real :
    rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts.HoldsForAllExponentsWithHeads rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts.heads .real :=
  ⟨by simp [rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReductionRealLogarithmicParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealQuadraticKernelAngleParts.holds E rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction true true rfl rfl⟩

/-- When all parameters are one and x=1, neither kernel-weighted input is constant. -/
private theorem quadratic_parts_example (cot recip : Bool) :
    ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt (fun t : ℝ =>
      let A := 1 + Real.arctan (if cot then t⁻¹ else t)
      if recip then A * (t*(1+t^2))⁻¹ else t*A*(1+t^2)⁻¹) v 1 := by
  let s : ℝ := if cot then -1 else 1
  have d := hasDerivAt_id' (1 : ℝ)
  have hQ := (d.pow 2).const_add 1
  have hU : HasDerivAt (fun t : ℝ => 1 + Real.arctan (if cot then t⁻¹ else t)) (s/2) 1 := by
    cases cot
    · have h := (hasDerivAt_scaled_arctan 1 1).const_add 1
      norm_num [s] at h ⊢
      exact h
    · have h := (hasDerivAt_scaled_arccot (c := 1) (t := 1) (by norm_num)).const_add 1
      norm_num [s] at h ⊢
      exact h
  cases recip
  · refine ⟨s/4, ?_, ?_⟩
    · cases cot <;> norm_num [s]
    · have h := (d.mul hU).mul (hQ.inv (by norm_num))
      exact h.congr_deriv (by norm_num; ring)
  · refine ⟨s/4 - (1 + Real.pi/4), ?_, ?_⟩
    · cases cot <;> simp [s] <;> linarith [Real.pi_pos]
    · have h := hU.mul ((d.mul hQ).inv (by norm_num))
      exact h.congr_deriv (by norm_num [Real.arctan_one]; ring)

end OSR.Rubi
