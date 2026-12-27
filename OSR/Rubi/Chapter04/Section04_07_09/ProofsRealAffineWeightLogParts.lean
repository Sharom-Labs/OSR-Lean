module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules003To104
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Real logarithmic integration by parts for a trigonometric denominator -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealAffineWeightLogParts

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def div := Expr.app2 .div
def t := Expr.var "x"
def m := Expr.var "m"
def f := Expr.var "f"
def u := add (.var "e") (mul f t)
def angle := add (.var "c") (mul (.var "d") t)
def den (cosine : Bool) := add (.var "a") (mul (.var "b") (.app1 (if cosine then .cos else .sin) angle))
def num (cosine : Bool) := Expr.app1 (if cosine then .sin else .cos) angle
def speed (cosine : Bool) := mul (.var "b") (if cosine then .app1 .neg (.var "d") else .var "d")
def logarithm (cosine : Bool) := Expr.app1 .ln (.app1 .abs (den cosine))
def chart (r : CalculusRule) (cosine : Bool) : CalculusRule :=
  { r with
    body := mul (mul (.pow u m) (num cosine)) (.pow (den cosine) (.int (-1)))
    result := div (sub (mul (.pow u m) (logarithm cosine)) (mul (mul f m) (.var "I1"))) (speed cosine)
    integrals := [("I1", mul (.pow u (sub m (.int 1))) (logarithm cosine))]
    description := "Integrate by parts with the real logarithmic derivative of the denominator"
    conditions := [.ne (speed cosine) (.int 0)] }

private theorem log_parts {U D N Φ : ℝ → ℝ} {x m f k : ℝ}
    (hU : HasDerivAt U f x) (hD : HasDerivAt D (k * N x) x)
    (hp : RealPowerIsDefined (U x) m) (hd : D x ≠ 0) (hk : k ≠ 0)
    (hΦ : HasDerivAt Φ (U x ^ (m-1) * Real.log (D x)) x) :
    HasDerivAt (fun v => (U v ^ m * Real.log (D v) - f * m * Φ v) / k)
      (U x ^ m * N x * (D x)⁻¹) x := by
  have hP := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := U) hp hU
  have he : U x ^ (m-1) = U x ^ m * (U x)⁻¹ := by
    simpa [PowerExtension.real, sub_eq_add_neg] using PowerDerivativeLaws.real.pow_add_int (U x) m (-1) hp.ne_zero
  refine (((hP.fun_mul (hD.log hd)).fun_sub (hΦ.const_mul (f*m))).div_const k).congr_deriv ?_
  simp only [PowerExtension.real] at *
  rw [he]
  field_simp [hk, hp.ne_zero, hd]
  ring

open Lean.Parser.Tactic in
macro "read_affine_log_parts" loc:(location)? : tactic =>
  `(tactic| simp [chart, RealAffineWeightLogParts.add, RealAffineWeightLogParts.mul, RealAffineWeightLogParts.sub,
    RealAffineWeightLogParts.div, angle, den, num, speed, logarithm, u, m, f, t,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    Real.log_abs, Real.rpow_neg_one, intValue_real_neg_one, mul_ne_zero_iff] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cosine : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r cosine).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cosine).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases cosine <;> intro env hc x hF
  all_goals
    read_affine_log_parts at hc hF ⊢
    obtain ⟨hb, hd⟩ := hc
    obtain ⟨hU, hD⟩ := hF
    have hn := hD.mono fun _ hp => hp.elim id RealPowerIsDefined.ne_zero
    have hP := hU.mono fun _ hp => RealPowerIsDefined.sub_int hp 1
    simp only [Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at hP
    refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simpa using And.intro hP hn
    · simp [hU, hn, hb, hd]
    · have hz := ((hasDerivAt_id' x).const_mul (env "d")).const_add (env "c")
      have hu : HasDerivAt (fun v => env "e" + env "f" * v) (env "f") x := by
        simpa using ((hasDerivAt_id' x).const_mul (env "f")).const_add (env "e")
      first
      | have hh : HasDerivAt (fun v => env "a" + env "b" * Real.sin (env "c" + env "d" * v))
            ((env "b" * env "d") * Real.cos (env "c" + env "d" * x)) x :=
          ((hz.sin.const_mul (env "b")).const_add (env "a")).congr_deriv (by ring)
        exact log_parts (D := fun v => env "a" + env "b" * Real.sin (env "c" + env "d" * v))
          (N := fun v => Real.cos (env "c" + env "d" * v)) (Φ := Φ "I1") hu hh hU.self_of_nhds hn.self_of_nhds (mul_ne_zero hb hd) hΦ
      | have hh : HasDerivAt (fun v => env "a" + env "b" * Real.cos (env "c" + env "d" * v))
            ((env "b" * -env "d") * Real.sin (env "c" + env "d" * x)) x :=
          ((hz.cos.const_mul (env "b")).const_add (env "a")).congr_deriv (by ring)
        simpa only [mul_neg] using log_parts
          (D := fun v => env "a" + env "b" * Real.cos (env "c" + env "d" * v))
          (N := fun v => Real.sin (env "c" + env "d" * v)) (Φ := Φ "I1") hu hh hU.self_of_nhds hn.self_of_nhds (mul_ne_zero hb (neg_ne_zero.mpr hd)) hΦ

end RealAffineWeightLogParts

/-- Use the real logarithmic derivative of the trigonometric denominator. -/
def rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionRealLogParts : CalculusRule :=
  { RealAffineWeightLogParts.chart rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction false with id := "integration.rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionRealLogParts" }

def rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionRealLogParts.heads : List HeadSemantics := []

theorem rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionRealLogParts_holds_real :
    rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionRealLogParts.HoldsForAllExponentsWithHeads rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionRealLogParts.heads .real :=
  ⟨by simp [rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionRealLogParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealAffineWeightLogParts.holds E rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReduction false rfl rfl⟩

private theorem affine_weight_log_parts_equal_sin_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionRealLogParts
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "c" then 0
      else if v = "a" then 1 else if v = "m" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule003LinearPowerTimesCosOverLinearInSinReductionRealLogParts]
  read_affine_log_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Use the real logarithmic derivative of the trigonometric denominator. -/
def rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionRealLogParts : CalculusRule :=
  { RealAffineWeightLogParts.chart rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction true with id := "integration.rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionRealLogParts" }

def rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionRealLogParts.heads : List HeadSemantics := []

theorem rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionRealLogParts_holds_real :
    rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionRealLogParts.HoldsForAllExponentsWithHeads rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionRealLogParts.heads .real :=
  ⟨by simp [rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionRealLogParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealAffineWeightLogParts.holds E rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReduction true rfl rfl⟩

private theorem affine_weight_log_parts_equal_cos_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionRealLogParts
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "c" then Real.pi / 2
      else if v = "a" then 1 else if v = "m" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule004LinearPowerTimesSinOverLinearInCosReductionRealLogParts]
  read_affine_log_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Use the real logarithmic derivative of the trigonometric denominator. -/
def rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionRealLogParts : CalculusRule :=
  { RealAffineWeightLogParts.chart rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction false with id := "integration.rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionRealLogParts" }

def rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionRealLogParts.heads : List HeadSemantics := []

theorem rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionRealLogParts_holds_real :
    rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionRealLogParts.HoldsForAllExponentsWithHeads rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionRealLogParts.heads .real :=
  ⟨by simp [rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionRealLogParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealAffineWeightLogParts.holds E rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReduction false rfl rfl⟩

private theorem affine_weight_log_parts_positive_sin_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionRealLogParts
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "c" then 0
      else if v = "a" then 2 else if v = "m" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule005LinearPowerTimesCosOverLinearInSinReductionRealLogParts]
  read_affine_log_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Use the real logarithmic derivative of the trigonometric denominator. -/
def rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionRealLogParts : CalculusRule :=
  { RealAffineWeightLogParts.chart rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction true with id := "integration.rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionRealLogParts" }

def rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionRealLogParts.heads : List HeadSemantics := []

theorem rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionRealLogParts_holds_real :
    rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionRealLogParts.HoldsForAllExponentsWithHeads rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionRealLogParts.heads .real :=
  ⟨by simp [rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionRealLogParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealAffineWeightLogParts.holds E rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReduction true rfl rfl⟩

private theorem affine_weight_log_parts_positive_cos_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionRealLogParts
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "c" then Real.pi / 2
      else if v = "a" then 2 else if v = "m" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule006LinearPowerTimesSinOverLinearInCosReductionRealLogParts]
  read_affine_log_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Use the real logarithmic derivative of the trigonometric denominator. -/
def rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionRealLogParts : CalculusRule :=
  { RealAffineWeightLogParts.chart rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction false with id := "integration.rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionRealLogParts" }

def rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionRealLogParts.heads : List HeadSemantics := []

theorem rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionRealLogParts_holds_real :
    rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionRealLogParts.HoldsForAllExponentsWithHeads rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionRealLogParts.heads .real :=
  ⟨by simp [rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionRealLogParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealAffineWeightLogParts.holds E rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReduction false rfl rfl⟩

private theorem affine_weight_log_parts_negative_sin_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionRealLogParts
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "c" then 0
      else if v = "a" then (1 / 2) else if v = "m" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule007LinearPowerTimesCosOverLinearInSinReductionRealLogParts]
  read_affine_log_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Use the real logarithmic derivative of the trigonometric denominator. -/
def rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionRealLogParts : CalculusRule :=
  { RealAffineWeightLogParts.chart rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction true with id := "integration.rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionRealLogParts" }

def rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionRealLogParts.heads : List HeadSemantics := []

theorem rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionRealLogParts_holds_real :
    rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionRealLogParts.HoldsForAllExponentsWithHeads rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionRealLogParts.heads .real :=
  ⟨by simp [rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionRealLogParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealAffineWeightLogParts.holds E rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReduction true rfl rfl⟩

private theorem affine_weight_log_parts_negative_cos_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionRealLogParts
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "c" then Real.pi / 2
      else if v = "a" then (1 / 2) else if v = "m" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_09Rule008LinearPowerTimesSinOverLinearInCosReductionRealLogParts]
  read_affine_log_parts
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

end OSR.Rubi
