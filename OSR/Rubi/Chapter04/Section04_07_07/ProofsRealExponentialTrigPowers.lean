module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules009To046AndUnreleasedRules045To046
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules021To024
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Nonresonant real recurrences for sine and cosine powers with exponential weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealExponentialTrigPowers

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def sq (v : Expr) := Expr.pow v (.int 2)
def b := Expr.var "b"
def c := Expr.var "c"
def e := Expr.var "e"
def f := Expr.var "F"
def rate := mul (mul c b) (.app1 .ln f)
def weight := Expr.pow f (mul c (add (.var "a") (mul b (.var "x"))))
def arg (shift : Bool) := add (if shift then add (.var "d") (mul (.var "k") (.const .pi)) else .var "d") (mul e (.var "x"))
def trig (sine : Bool) := if sine then UnaryOperation.sin else .cos
def sourceTrig (sine reciprocal : Bool) := if reciprocal then (if sine then UnaryOperation.csc else .sec) else trig sine
def base (sine shift : Bool) := Expr.app1 (trig sine) (arg shift)
def slope (sine shift : Bool) := mul e (if sine then .app1 .cos (arg shift) else .app1 .neg (.app1 .sin (arg shift)))
def exponent (reciprocal : Bool) := if reciprocal then Expr.app1 .neg (.var "n") else .var "n"
def top (reciprocal raiseOrder : Bool) := if raiseOrder then add (exponent reciprocal) (.int 2) else exponent reciprocal
def norm (j : Expr) := add (sq rate) (sq (mul j e))
def cross (j : Expr) := mul (mul j (sub j (.int 1))) (sq e)
def boundary (sine shift : Bool) (j : Expr) :=
  mul weight (sub (mul rate (.pow (base sine shift) j))
    (mul (mul j (slope sine shift)) (.pow (base sine shift) (sub j (.int 1)))))

def chart (r : CalculusRule) (sine reciprocal shift raiseOrder : Bool) : CalculusRule :=
  let j := top reciprocal raiseOrder
  let A := norm j
  let B := cross j
  let t := boundary sine shift j
  let i := Expr.var "I1"
  { r with
    shape := .antiderivRec
    x := "x"
    body := mul weight (.pow (.app1 (sourceTrig sine reciprocal) (arg shift)) (.var "n"))
    result := if raiseOrder then div (sub (mul A i) t) B else div (add t (mul B i)) A
    integrals := [("I1", mul weight (.pow (base sine shift) (if raiseOrder then j else sub j (.int 2))))]
    description := "Real weighted trigonometric power recurrence with the nonresonant term retained"
    conditions := [.gt f (.int 0), .ne (if raiseOrder then B else A) (.int 0)] }

private theorem inverse_power {u n : ℝ} (h : RealPowerIsDefined u⁻¹ n) :
    RealPowerIsDefined u (-n) ∧ u ^ (-n) = u⁻¹ ^ n := by
  have hn : u ≠ 0 := fun h0 => h.ne_zero (by simp [h0])
  by_cases hz : ∃ k : ℤ, n = k
  · obtain ⟨k, rfl⟩ := hz
    refine ⟨by simpa using RealPowerIsDefined.of_int_exponent hn (-k), ?_⟩
    rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg, inv_zpow]
  · have hp := inv_pos.mp (h.pos hz)
    exact ⟨.inl hp, by rw [Real.rpow_neg hp.le, Real.inv_rpow hp.le]⟩

private theorem boundary_derivative {W V E : ℝ → ℝ} {x l f j : ℝ}
    (hW : HasDerivAt W (V x) x) (hV : HasDerivAt V (-(f^2 * W x)) x)
    (hE : HasDerivAt E (l * E x) x) (hG : V x ^ 2 = f^2 * (1 - W x ^ 2))
    (hp : RealPowerIsDefined (W x) j) :
    HasDerivAt (fun v => E v * (l * W v ^ j - (j * V v) * W v ^ (j - 1)))
      ((l^2 + (j*f)^2) * (E x * W x ^ j) - (j*(j-1)*f^2) * (E x * W x ^ (j-2))) x := by
  have p1 : RealPowerIsDefined (W x) (j-1) := by simpa [sub_eq_add_neg] using hp.sub_int 1
  have hd := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := W) hp hW
  have hd1 := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := W) p1 hW
  have h1 : W x ^ (j-1) = W x ^ j * (W x)⁻¹ := by
    simpa [PowerExtension.real, sub_eq_add_neg] using PowerDerivativeLaws.real.pow_add_int (W x) j (-1) hp.ne_zero
  have h2 : W x ^ (j-2) = W x ^ j * (W x ^ 2)⁻¹ := by
    simpa [PowerExtension.real, sub_eq_add_neg, zpow_neg] using PowerDerivativeLaws.real.pow_add_int (W x) j (-2) hp.ne_zero
  refine (hE.fun_mul ((hd.const_mul l).fun_sub ((hV.const_mul j).fun_mul hd1))).congr_deriv ?_
  simp only [PowerExtension.real] at *
  rw [h1, h2]
  field_simp [hp.ne_zero]
  linear_combination -E x * j * (j-1) * W x ^ j * hG

private theorem raise_power {W V E Φ : ℝ → ℝ} {x l f n : ℝ}
    (hW : HasDerivAt W (V x) x) (hV : HasDerivAt V (-(f^2 * W x)) x)
    (hE : HasDerivAt E (l * E x) x) (hG : V x ^ 2 = f^2 * (1 - W x ^ 2))
    (hp : RealPowerIsDefined (W x) (n+2)) (hB : (n+2)*(n+2-1)*f^2 ≠ 0)
    (hΦ : HasDerivAt Φ (E x * W x ^ (n+2)) x) :
    HasDerivAt (fun v => ((l^2 + ((n+2)*f)^2)*Φ v -
      E v * (l * W v ^ (n+2) - ((n+2) * V v) * W v ^ (n+2-1))) / ((n+2)*(n+2-1)*f^2))
      (E x * W x ^ n) x := by
  have hD := boundary_derivative hW hV hE hG hp
  refine (((hΦ.const_mul (l^2 + ((n+2)*f)^2)).fun_sub hD).div_const _).congr_deriv ?_
  rw [show n+2-2=n by ring]
  apply (div_eq_iff hB).2
  ring

private theorem lower_power {W V E Φ : ℝ → ℝ} {x l f n : ℝ}
    (hW : HasDerivAt W (V x) x) (hV : HasDerivAt V (-(f^2 * W x)) x)
    (hE : HasDerivAt E (l * E x) x) (hG : V x ^ 2 = f^2 * (1 - W x ^ 2))
    (hp : RealPowerIsDefined (W x) n) (hA : l^2+(n*f)^2 ≠ 0)
    (hΦ : HasDerivAt Φ (E x * W x ^ (n-2)) x) :
    HasDerivAt (fun v => (E v * (l * W v ^ n - (n * V v) * W v ^ (n-1)) +
      (n*(n-1)*f^2)*Φ v) / (l^2 + (n*f)^2)) (E x * W x ^ n) x := by
  have hD := boundary_derivative hW hV hE hG hp
  refine ((hD.fun_add (hΦ.const_mul (n*(n-1)*f^2))).div_const _).congr_deriv ?_
  apply (div_eq_iff hA).2
  ring

private theorem weight_derivative {F a b c x : ℝ} (hF : 0 < F) :
    HasDerivAt (fun v => F ^ (c*(a+b*v))) ((c*b*Real.log F) * F ^ (c*(a+b*x))) x := by
  simp only [Real.rpow_def_of_pos hF]
  have h := ((((hasDerivAt_id' x).const_mul b).const_add a).const_mul c).const_mul (Real.log F)
  convert h.exp using 1
  ring

private theorem trig_derivatives (sine : Bool) (d e x : ℝ) :
    let W v := if sine then Real.sin (d+e*v) else Real.cos (d+e*v)
    let V v := e*(if sine then Real.cos (d+e*v) else -Real.sin (d+e*v))
    HasDerivAt W (V x) x ∧ HasDerivAt V (-(e^2 * W x)) x ∧ V x ^ 2 = e^2*(1-W x^2) := by
  have hz := ((hasDerivAt_id' x).const_mul e).const_add d
  cases sine
  · refine ⟨hz.cos.congr_deriv (by simp; ring), (hz.sin.neg.const_mul e).congr_deriv (by simp; ring), ?_⟩
    simp
    linear_combination e^2 * Real.sin_sq_add_cos_sq (d+e*x)
  · refine ⟨hz.sin.congr_deriv (by simp; ring), (hz.cos.const_mul e).congr_deriv (by simp; ring), ?_⟩
    simp
    linear_combination e^2 * Real.sin_sq_add_cos_sq (d+e*x)

open Lean.Parser.Tactic in
macro "read_exp_trig" loc:(location)? : tactic =>
  `(tactic| simp [chart, boundary, norm, cross, top, exponent, base, slope, sourceTrig, trig, arg, weight, rate,
    RealExponentialTrigPowers.add, RealExponentialTrigPowers.sub, RealExponentialTrigPowers.mul,
    RealExponentialTrigPowers.div, RealExponentialTrigPowers.sq, RealExponentialTrigPowers.b,
    RealExponentialTrigPowers.c, RealExponentialTrigPowers.e, RealExponentialTrigPowers.f,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, RealFunctions.sec, RealFunctions.csc,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, intValue_real_two, one_div, mul_neg] $[$loc]?)

private theorem add_two {u n : ℝ} (h : RealPowerIsDefined u n) : RealPowerIsDefined u (n+2) :=
  by simpa only [Int.cast_ofNat, PowerExtension.real, RealPowerIsDefined] using PowerDerivativeLaws.real.defined_add_int 2 h

set_option hygiene false in
macro "finish_exp_trig" "(" sn:term "," ph:term "," p:term ")" : tactic => `(tactic| (
    let W v := if $sn then Real.sin ($ph + env "e" * v) else Real.cos ($ph + env "e" * v)
    let V v := env "e" * (if $sn then Real.cos ($ph + env "e" * v) else -Real.sin ($ph + env "e" * v))
    have h := trig_derivatives $sn $ph (env "e") x
    have hd₁ := hU.mono fun _ hv => RealPowerIsDefined.sub_int hv 1
    have hd₂ := hU.mono fun _ hv => RealPowerIsDefined.sub_int hv 2
    have hu₂ := hU.mono fun _ hv => add_two hv
    have hu₂' := hu₂.mono fun _ hv => RealPowerIsDefined.sub_int hv 1
    simp only [Int.cast_ofNat, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at hd₁ hd₂ hu₂'
    refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp [hE, hd₂, hu₂]
    · simp [hE, hU, hd₁, hu₂, hu₂', hF0, hz] <;> simpa [add_comm] using hz
    · first
      | have h₁ := lower_power (W := W) (V := V) (f := env "e") (n := $p) h.1 h.2.1 hD h.2.2 hU.self_of_nhds (by simpa [neg_mul] using hz) hΦ
        simpa only [W, V, ite_true, ite_false, Bool.false_eq_true, neg_mul, mul_neg, neg_sq, sub_eq_add_neg, neg_neg] using h₁
      | have h₁ := raise_power (W := W) (V := V) (f := env "e") (n := $p) h.1 h.2.1 hD h.2.2 hu₂.self_of_nhds (by simpa using hz) hΦ
        simpa only [W, V, ite_true, ite_false, Bool.false_eq_true, neg_mul, mul_neg, neg_sq, sub_eq_add_neg, neg_neg] using h₁
  ))

set_option maxHeartbeats 400000 in
private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (sine reciprocal shift raiseOrder : Bool) :
    (chart r sine reciprocal shift raiseOrder).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r sine reciprocal shift raiseOrder).body := by
  cases sine <;> cases reciprocal <;> cases shift <;> cases raiseOrder
  all_goals
    intro env hc x hF
    read_exp_trig at hc hF ⊢
    obtain ⟨hF0, hz⟩ := hc
    obtain ⟨hE, hU⟩ := hF
    have hD := weight_derivative (a := env "a") (b := env "b") (c := env "c") (x := x) hF0
    try
      have hG := hU.2.mono fun _ h => (inverse_power h).1
      have hVal := (inverse_power hU.2.self_of_nhds).2
      rw [← hVal]
      replace hU := hG
  case false.false.false.false | false.false.false.true =>
    finish_exp_trig (false, (env "d"), (env "n"))
  case false.false.true.false | false.false.true.true =>
    finish_exp_trig (false, (env "d" + env "k" * Real.pi), (env "n"))
  case false.true.false.false | false.true.false.true =>
    finish_exp_trig (false, (env "d"), (-env "n"))
  case false.true.true.false | false.true.true.true =>
    finish_exp_trig (false, (env "d" + env "k" * Real.pi), (-env "n"))
  case true.false.false.false | true.false.false.true =>
    finish_exp_trig (true, (env "d"), (env "n"))
  case true.false.true.false | true.false.true.true =>
    finish_exp_trig (true, (env "d" + env "k" * Real.pi), (env "n"))
  case true.true.false.false | true.true.false.true =>
    finish_exp_trig (true, (env "d"), (-env "n"))
  case true.true.true.false | true.true.true.true =>
    finish_exp_trig (true, (env "d" + env "k" * Real.pi), (-env "n"))

end RealExponentialTrigPowers

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule005ExpTimesSinPowerClosedFormRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule005ExpTimesSinPowerClosedForm true false false true with id := "integration.rubi04_07_07Rule005ExpTimesSinPowerClosedFormRealRecurrence" }

def rubi04_07_07Rule005ExpTimesSinPowerClosedFormRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule005ExpTimesSinPowerClosedFormRealRecurrence_holds_real :
    rubi04_07_07Rule005ExpTimesSinPowerClosedFormRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule005ExpTimesSinPowerClosedFormRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule005ExpTimesSinPowerClosedFormRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule005ExpTimesSinPowerClosedForm true false false true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_5 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule005ExpTimesSinPowerClosedFormRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then Real.pi / 2
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule005ExpTimesSinPowerClosedFormRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule006ExpTimesCosPowerClosedFormRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule006ExpTimesCosPowerClosedForm false false false true with id := "integration.rubi04_07_07Rule006ExpTimesCosPowerClosedFormRealRecurrence" }

def rubi04_07_07Rule006ExpTimesCosPowerClosedFormRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule006ExpTimesCosPowerClosedFormRealRecurrence_holds_real :
    rubi04_07_07Rule006ExpTimesCosPowerClosedFormRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule006ExpTimesCosPowerClosedFormRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule006ExpTimesCosPowerClosedFormRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule006ExpTimesCosPowerClosedForm false false false true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_6 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule006ExpTimesCosPowerClosedFormRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then 0
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule006ExpTimesCosPowerClosedFormRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule009ExpTimesSinPowerRewritingRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule009ExpTimesSinPowerRewriting true false false false with id := "integration.rubi04_07_07Rule009ExpTimesSinPowerRewritingRealRecurrence" }

def rubi04_07_07Rule009ExpTimesSinPowerRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule009ExpTimesSinPowerRewritingRealRecurrence_holds_real :
    rubi04_07_07Rule009ExpTimesSinPowerRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule009ExpTimesSinPowerRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule009ExpTimesSinPowerRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule009ExpTimesSinPowerRewriting true false false false⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_9 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule009ExpTimesSinPowerRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then Real.pi / 2
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule009ExpTimesSinPowerRewritingRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]
  positivity

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule010ExpTimesCosPowerRewritingRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule010ExpTimesCosPowerRewriting false false false false with id := "integration.rubi04_07_07Rule010ExpTimesCosPowerRewritingRealRecurrence" }

def rubi04_07_07Rule010ExpTimesCosPowerRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule010ExpTimesCosPowerRewritingRealRecurrence_holds_real :
    rubi04_07_07Rule010ExpTimesCosPowerRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule010ExpTimesCosPowerRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule010ExpTimesCosPowerRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule010ExpTimesCosPowerRewriting false false false false⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_10 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule010ExpTimesCosPowerRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then 0
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule010ExpTimesCosPowerRewritingRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]
  positivity

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule015ExpTimesSecPowerClosedFormRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule015ExpTimesSecPowerClosedForm false true false true with id := "integration.rubi04_07_07Rule015ExpTimesSecPowerClosedFormRealRecurrence" }

def rubi04_07_07Rule015ExpTimesSecPowerClosedFormRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule015ExpTimesSecPowerClosedFormRealRecurrence_holds_real :
    rubi04_07_07Rule015ExpTimesSecPowerClosedFormRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule015ExpTimesSecPowerClosedFormRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule015ExpTimesSecPowerClosedFormRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule015ExpTimesSecPowerClosedForm false true false true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_15 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule015ExpTimesSecPowerClosedFormRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then 0
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule015ExpTimesSecPowerClosedFormRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule016ExpTimesCscPowerClosedFormRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule016ExpTimesCscPowerClosedForm true true false true with id := "integration.rubi04_07_07Rule016ExpTimesCscPowerClosedFormRealRecurrence" }

def rubi04_07_07Rule016ExpTimesCscPowerClosedFormRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule016ExpTimesCscPowerClosedFormRealRecurrence_holds_real :
    rubi04_07_07Rule016ExpTimesCscPowerClosedFormRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule016ExpTimesCscPowerClosedFormRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule016ExpTimesCscPowerClosedFormRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule016ExpTimesCscPowerClosedForm true true false true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_16 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule016ExpTimesCscPowerClosedFormRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then Real.pi / 2
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule016ExpTimesCscPowerClosedFormRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule021ExpTimesSecPowerClosedFormRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule021ExpTimesSecPowerClosedForm false true true true with id := "integration.rubi04_07_07Rule021ExpTimesSecPowerClosedFormRealRecurrence" }

def rubi04_07_07Rule021ExpTimesSecPowerClosedFormRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule021ExpTimesSecPowerClosedFormRealRecurrence_holds_real :
    rubi04_07_07Rule021ExpTimesSecPowerClosedFormRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule021ExpTimesSecPowerClosedFormRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule021ExpTimesSecPowerClosedFormRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule021ExpTimesSecPowerClosedForm false true true true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_21 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule021ExpTimesSecPowerClosedFormRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then 0 - Real.pi
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule021ExpTimesSecPowerClosedFormRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule022ExpTimesSecPowerClosedFormRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule022ExpTimesSecPowerClosedForm false true false true with id := "integration.rubi04_07_07Rule022ExpTimesSecPowerClosedFormRealRecurrence" }

def rubi04_07_07Rule022ExpTimesSecPowerClosedFormRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule022ExpTimesSecPowerClosedFormRealRecurrence_holds_real :
    rubi04_07_07Rule022ExpTimesSecPowerClosedFormRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule022ExpTimesSecPowerClosedFormRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule022ExpTimesSecPowerClosedFormRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule022ExpTimesSecPowerClosedForm false true false true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_22 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule022ExpTimesSecPowerClosedFormRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then 0
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule022ExpTimesSecPowerClosedFormRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule023ExpTimesCscPowerClosedFormRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule023ExpTimesCscPowerClosedForm true true true true with id := "integration.rubi04_07_07Rule023ExpTimesCscPowerClosedFormRealRecurrence" }

def rubi04_07_07Rule023ExpTimesCscPowerClosedFormRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormRealRecurrence_holds_real :
    rubi04_07_07Rule023ExpTimesCscPowerClosedFormRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule023ExpTimesCscPowerClosedFormRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule023ExpTimesCscPowerClosedFormRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule023ExpTimesCscPowerClosedForm true true true true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_23 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule023ExpTimesCscPowerClosedFormRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then Real.pi / 2 - Real.pi
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule023ExpTimesCscPowerClosedFormRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule024ExpTimesCscPowerClosedFormRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule024ExpTimesCscPowerClosedForm true true false true with id := "integration.rubi04_07_07Rule024ExpTimesCscPowerClosedFormRealRecurrence" }

def rubi04_07_07Rule024ExpTimesCscPowerClosedFormRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule024ExpTimesCscPowerClosedFormRealRecurrence_holds_real :
    rubi04_07_07Rule024ExpTimesCscPowerClosedFormRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule024ExpTimesCscPowerClosedFormRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule024ExpTimesCscPowerClosedFormRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule024ExpTimesCscPowerClosedForm true true false true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_24 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule024ExpTimesCscPowerClosedFormRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then Real.pi / 2
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule024ExpTimesCscPowerClosedFormRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule025ExpTimesSecPowerRewritingRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule025ExpTimesSecPowerRewriting false true false true with id := "integration.rubi04_07_07Rule025ExpTimesSecPowerRewritingRealRecurrence" }

def rubi04_07_07Rule025ExpTimesSecPowerRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule025ExpTimesSecPowerRewritingRealRecurrence_holds_real :
    rubi04_07_07Rule025ExpTimesSecPowerRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule025ExpTimesSecPowerRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule025ExpTimesSecPowerRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule025ExpTimesSecPowerRewriting false true false true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_25 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule025ExpTimesSecPowerRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then 0
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule025ExpTimesSecPowerRewritingRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Retain both terms of the real weighted-power recurrence. -/
def rubi04_07_07Rule026ExpTimesCscPowerRewritingRealRecurrence : CalculusRule :=
  { RealExponentialTrigPowers.chart rubi04_07_07Rule026ExpTimesCscPowerRewriting true true false true with id := "integration.rubi04_07_07Rule026ExpTimesCscPowerRewritingRealRecurrence" }

def rubi04_07_07Rule026ExpTimesCscPowerRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule026ExpTimesCscPowerRewritingRealRecurrence_holds_real :
    rubi04_07_07Rule026ExpTimesCscPowerRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule026ExpTimesCscPowerRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule026ExpTimesCscPowerRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTrigPowers.holds E rubi04_07_07Rule026ExpTimesCscPowerRewriting true true false true⟩

/-- At `F=2`, `n=3`, `x=0`, unit slopes and unit trigonometric base, the derivative is `2 log 2`. -/
private theorem weighted_trig_power_instance_26 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule026ExpTimesCscPowerRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then Real.pi / 2
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule026ExpTimesCscPowerRewritingRealRecurrence]
  read_exp_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

end OSR.Rubi
