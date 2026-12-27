module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # A real integration-by-parts recurrence for two powered affine phases -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealPairedTrigonometricPowers

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def phase (a b : String) := add (.var a) (mul (.var b) (.var "x"))
def trig (sine : Bool) (z : Expr) := Expr.app1 (if sine then .sin else .cos) z
def slope (sine : Bool) (z : Expr) := if sine then .app1 .cos z else Expr.app1 .neg (.app1 .sin z)

def chart (r : CalculusRule) (sine₁ sine₂ : Bool) : CalculusRule :=
  let z := phase "a" "b"
  let w := phase "c" "d"
  let S := trig sine₁ z
  let T := trig sine₂ w
  let U := slope sine₁ z
  let V := slope sine₂ w
  let p := Expr.var "p"
  let q := Expr.var "q"
  let b := Expr.var "b"
  let d := Expr.var "d"
  let B := mul (mul U (.pow S (sub p (.int 1)))) (.pow T q)
  let D := mul b p
  { r with
    body := mul (.pow S p) (.pow T q)
    result := div (sub (add (mul (mul b (sub p (.int 1))) (.var "I1")) (mul (mul d q) (.var "I2"))) B) D
    integrals := [("I1", mul (.pow S (sub p (.int 2))) (.pow T q)),
      ("I2", mul (mul U (.pow S (sub p (.int 1)))) (mul V (.pow T (sub q (.int 1)))))]
    description := "Reduce the first real trigonometric power by differentiating its complementary factor"
    conditions := [.ne D (.int 0)] }

private theorem reduce {S T U V I J : ℝ → ℝ} {x p q b d : ℝ}
    (hS : HasDerivAt S (b * U x) x) (hT : HasDerivAt T (d * V x) x)
    (hU : HasDerivAt U (-(b * S x)) x) (hunit : U x ^ 2 + S x ^ 2 = 1)
    (hp : RealPowerIsDefined (S x) p) (hq : RealPowerIsDefined (T x) q) (hbp : b*p ≠ 0)
    (hI : HasDerivAt I (S x ^ (p-2) * T x ^ q) x)
    (hJ : HasDerivAt J (U x * S x ^ (p-1) * (V x * T x ^ (q-1))) x) :
    HasDerivAt (fun v => (b*(p-1)*I v + d*q*J v - U v * S v ^ (p-1) * T v ^ q) / (b*p))
      (S x ^ p * T x ^ q) x := by
  have hp₁ : RealPowerIsDefined (S x) (p-1) := by simpa [sub_eq_add_neg] using hp.sub_int 1
  have hpow := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := S) hp₁ hS
  have hqpow := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := T) hq hT
  have p₁ : S x ^ (p-1) = S x ^ p * (S x)⁻¹ := by
    simpa [PowerExtension.real, sub_eq_add_neg] using PowerDerivativeLaws.real.pow_add_int (S x) p (-1) hp.ne_zero
  have p₂ : S x ^ (p-2) = S x ^ p * (S x ^ 2)⁻¹ := by
    simpa [PowerExtension.real, sub_eq_add_neg, zpow_neg] using PowerDerivativeLaws.real.pow_add_int (S x) p (-2) hp.ne_zero
  have q₁ : T x ^ (q-1) = T x ^ q * (T x)⁻¹ := by
    simpa [PowerExtension.real, sub_eq_add_neg] using PowerDerivativeLaws.real.pow_add_int (T x) q (-1) hq.ne_zero
  refine ((((hI.const_mul (b*(p-1))).fun_add (hJ.const_mul (d*q))).fun_sub ((hU.fun_mul hpow).fun_mul hqpow)).div_const _).congr_deriv ?_
  simp only [PowerExtension.real] at *
  rw [p₁, p₂, q₁]
  field_simp [hp.ne_zero, hq.ne_zero, (mul_ne_zero_iff.mp hbp).1, (mul_ne_zero_iff.mp hbp).2]
  linear_combination -b * (p-1) * S x ^ p * T x ^ q * T x * hunit

private theorem trig_derivative (sine : Bool) (a b x : ℝ) :
    let S := fun t => if sine then Real.sin (a+b*t) else Real.cos (a+b*t)
    let U := fun t => if sine then Real.cos (a+b*t) else -Real.sin (a+b*t)
    HasDerivAt S (b * U x) x ∧ HasDerivAt U (-(b * S x)) x ∧ U x ^ 2 + S x ^ 2 = 1 := by
  have hz := ((hasDerivAt_id' x).const_mul b).const_add a
  cases sine
  · exact ⟨hz.cos.congr_deriv (by simp; ring), hz.sin.neg.congr_deriv (by simp; ring), by simp [Real.sin_sq_add_cos_sq]⟩
  · exact ⟨hz.sin.congr_deriv (by simp; ring), hz.cos.congr_deriv (by simp; ring), by simp [add_comm, Real.sin_sq_add_cos_sq]⟩

open Lean.Parser.Tactic in
macro "read_paired_trig" loc:(location)? : tactic =>
  `(tactic| simp [chart, phase, trig, slope, RealPairedTrigonometricPowers.add,
    RealPairedTrigonometricPowers.sub, RealPairedTrigonometricPowers.mul, RealPairedTrigonometricPowers.div,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    intValue_real_two, mul_ne_zero_iff] $[$loc]?)

set_option hygiene false in
macro "finish_paired_trig" "(" s:term "," t:term ")" : tactic => `(tactic| (
  let S v := if $s then Real.sin (env "a" + env "b" * v) else Real.cos (env "a" + env "b" * v)
  let T v := if $t then Real.sin (env "c" + env "d" * v) else Real.cos (env "c" + env "d" * v)
  let U v := if $s then Real.cos (env "a" + env "b" * v) else -Real.sin (env "a" + env "b" * v)
  let V v := if $t then Real.cos (env "c" + env "d" * v) else -Real.sin (env "c" + env "d" * v)
  have hS := trig_derivative $s (env "a") (env "b") x
  have hT := trig_derivative $t (env "c") (env "d") x
  have hh := reduce (S := S) (T := T) (U := U) (V := V) (I := Φ "I1") (J := Φ "I2")
    hS.1 hT.1 hS.2.1 hS.2.2 hp.self_of_nhds hq.self_of_nhds (mul_ne_zero hb hn) hI
    (by simpa only [S, T, U, V, ite_true, ite_false, Bool.false_eq_true, neg_mul, mul_neg, neg_neg] using hJ)
  simpa only [S, T, U, V, ite_true, ite_false, Bool.false_eq_true, neg_mul, mul_neg, neg_neg, sub_neg_eq_add] using hh
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (sine₁ sine₂ : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r sine₁ sine₂).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r sine₁ sine₂).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases sine₁ <;> cases sine₂ <;> intro env hc x hF
  all_goals
    read_paired_trig at hc hF ⊢
    obtain ⟨hb, hn⟩ := hc
    obtain ⟨hp, hq⟩ := hF
    have hp₁ := hp.mono fun _ h => RealPowerIsDefined.sub_int h 1
    have hp₂ := hp.mono fun _ h => RealPowerIsDefined.sub_int h 2
    have hq₁ := hq.mono fun _ h => RealPowerIsDefined.sub_int h 1
    simp only [Int.cast_one, Int.cast_ofNat, neg_one_mul, ← sub_eq_add_neg] at hp₁ hp₂ hq₁
    refine ⟨?_, fun Φ hI hJ => ⟨?_, ?_⟩⟩
    · simp [hp₁, hp₂, hq, hq₁]
    · simp [hp₁, hq, hb, hn]
  case false.false => finish_paired_trig (false, false)
  case false.true => finish_paired_trig (false, true)
  case true.false => finish_paired_trig (true, false)
  case true.true => finish_paired_trig (true, true)

end RealPairedTrigonometricPowers

/-- Lower the first trigonometric power in real arithmetic. -/
def rubi04_07_09Rule039TwoSinPowersRewritingRealRecurrence : CalculusRule :=
  { RealPairedTrigonometricPowers.chart rubi04_07_09Rule039TwoSinPowersRewriting true true with id := "integration.rubi04_07_09Rule039TwoSinPowersRewritingRealRecurrence" }

def rubi04_07_09Rule039TwoSinPowersRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_09Rule039TwoSinPowersRewritingRealRecurrence_holds_real :
    rubi04_07_09Rule039TwoSinPowersRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_09Rule039TwoSinPowersRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_09Rule039TwoSinPowersRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealPairedTrigonometricPowers.holds E rubi04_07_09Rule039TwoSinPowersRewriting true true rfl rfl⟩

private theorem paired_trig_sin_sin_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule039TwoSinPowersRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "a" ∨ v = "c" then Real.pi/4
      else if v = "d" then 2 else if v = "p" then 3 else if v = "q" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule039TwoSinPowersRewritingRealRecurrence]
  read_paired_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Lower the first trigonometric power in real arithmetic. -/
def rubi04_07_09Rule040TwoCosPowersRewritingRealRecurrence : CalculusRule :=
  { RealPairedTrigonometricPowers.chart rubi04_07_09Rule040TwoCosPowersRewriting false false with id := "integration.rubi04_07_09Rule040TwoCosPowersRewritingRealRecurrence" }

def rubi04_07_09Rule040TwoCosPowersRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_09Rule040TwoCosPowersRewritingRealRecurrence_holds_real :
    rubi04_07_09Rule040TwoCosPowersRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_09Rule040TwoCosPowersRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_09Rule040TwoCosPowersRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealPairedTrigonometricPowers.holds E rubi04_07_09Rule040TwoCosPowersRewriting false false rfl rfl⟩

private theorem paired_trig_cos_cos_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule040TwoCosPowersRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "a" ∨ v = "c" then Real.pi/4
      else if v = "d" then 2 else if v = "p" then 3 else if v = "q" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule040TwoCosPowersRewritingRealRecurrence]
  read_paired_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Lower the first trigonometric power in real arithmetic. -/
def rubi04_07_09Rule041SinPowerTimesCosPowerRewritingRealRecurrence : CalculusRule :=
  { RealPairedTrigonometricPowers.chart rubi04_07_09Rule041SinPowerTimesCosPowerRewriting true false with id := "integration.rubi04_07_09Rule041SinPowerTimesCosPowerRewritingRealRecurrence" }

def rubi04_07_09Rule041SinPowerTimesCosPowerRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_09Rule041SinPowerTimesCosPowerRewritingRealRecurrence_holds_real :
    rubi04_07_09Rule041SinPowerTimesCosPowerRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_09Rule041SinPowerTimesCosPowerRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_09Rule041SinPowerTimesCosPowerRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealPairedTrigonometricPowers.holds E rubi04_07_09Rule041SinPowerTimesCosPowerRewriting true false rfl rfl⟩

private theorem paired_trig_sin_cos_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule041SinPowerTimesCosPowerRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "a" ∨ v = "c" then Real.pi/4
      else if v = "d" then 2 else if v = "p" then 3 else if v = "q" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule041SinPowerTimesCosPowerRewritingRealRecurrence]
  read_paired_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Lower the first trigonometric power in real arithmetic. -/
def rubi04_07_09Rule042CosPowerTimesSinPowerRewritingRealRecurrence : CalculusRule :=
  { RealPairedTrigonometricPowers.chart rubi04_07_09Rule042CosPowerTimesSinPowerRewriting false true with id := "integration.rubi04_07_09Rule042CosPowerTimesSinPowerRewritingRealRecurrence" }

def rubi04_07_09Rule042CosPowerTimesSinPowerRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_09Rule042CosPowerTimesSinPowerRewritingRealRecurrence_holds_real :
    rubi04_07_09Rule042CosPowerTimesSinPowerRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_09Rule042CosPowerTimesSinPowerRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_09Rule042CosPowerTimesSinPowerRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealPairedTrigonometricPowers.holds E rubi04_07_09Rule042CosPowerTimesSinPowerRewriting false true rfl rfl⟩

private theorem paired_trig_cos_sin_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule042CosPowerTimesSinPowerRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "a" ∨ v = "c" then Real.pi/4
      else if v = "d" then 2 else if v = "p" then 3 else if v = "q" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule042CosPowerTimesSinPowerRewritingRealRecurrence]
  read_paired_trig
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four]

end OSR.Rubi
