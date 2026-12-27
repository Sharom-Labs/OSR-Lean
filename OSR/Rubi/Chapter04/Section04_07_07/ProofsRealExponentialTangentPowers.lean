module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.ProofsRealExponentialTrigPowers
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Exponent-lowering real recurrences for weighted tangent and cotangent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealExponentialTangentPowers
open RealExponentialTrigPowers (mul sub div arg weight rate e f)

def poleSlope (cot : Bool) : Expr := if cot then .app1 .neg e else e

def basis (cot : Bool) : Expr := .app1 (if cot then .cot else .tan) (arg false)

def rule (r : CalculusRule) (cot : Bool) : CalculusRule :=
  let p := sub (.var "n") (.int 1)
  let den := mul (poleSlope cot) p
  let H := fun j => mul weight (.pow (basis cot) j)
  { r with
    result := sub (div (sub (H p) (mul rate (.var "I1"))) den) (.var "I2")
    integrals := [("I1", H p), ("I2", H (sub (.var "n") (.int 2)))]
    description := "Lower the exponent of weighted real tangent or cotangent by differentiation"
    conditions := [.gt f (.int 0), .ne den (.int 0)] }

private theorem lower {W E I J : ℝ → ℝ} {x n l k : ℝ}
    (hW : HasDerivAt W (k * (1 + W x ^ 2)) x) (hE : HasDerivAt E (l * E x) x)
    (hp : RealPowerIsDefined (W x) n) (hk : k * (n - 1) ≠ 0)
    (hI : HasDerivAt I (E x * W x ^ (n-1)) x) (hJ : HasDerivAt J (E x * W x ^ (n-2)) x) :
    HasDerivAt (fun v => (E v * W v ^ (n-1) - l * I v) / (k * (n-1)) - J v)
      (E x * W x ^ n) x := by
  have h₁ : RealPowerIsDefined (W x) (n-1) := by
    simpa [sub_eq_add_neg] using hp.sub_int 1
  have hd := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := W) h₁ hW
  have h₀ : W x ^ (n-1) = W x ^ n * (W x)⁻¹ := by
    simpa [PowerExtension.real, sub_eq_add_neg] using PowerDerivativeLaws.real.pow_add_int (W x) n (-1) hp.ne_zero
  have h₂ : W x ^ (n-2) = W x ^ n * (W x ^ 2)⁻¹ := by
    simpa [PowerExtension.real, sub_eq_add_neg, zpow_neg] using PowerDerivativeLaws.real.pow_add_int (W x) n (-2) hp.ne_zero
  refine ((((hE.fun_mul hd).fun_sub (hI.const_mul l)).div_const _).fun_sub hJ).congr_deriv ?_
  simp only [PowerExtension.real] at *
  rw [h₀, h₂]
  field_simp [hp.ne_zero, (mul_ne_zero_iff.mp hk).1, (mul_ne_zero_iff.mp hk).2]
  ring

private theorem weighted_exp {F a b c x : ℝ} (hF : 0 < F) :
    HasDerivAt (fun v => F ^ (c*(a+b*v))) ((c*b*Real.log F) * F ^ (c*(a+b*x))) x := by
  simp only [Real.rpow_def_of_pos hF]
  have h := ((((hasDerivAt_id' x).const_mul b).const_add a).const_mul c).const_mul (Real.log F)
  convert h.exp using 1
  ring

private theorem tan_derivative {d e x : ℝ} (hc : Real.cos (d+e*x) ≠ 0) :
    HasDerivAt (fun v => Real.tan (d+e*v)) (e * (1 + Real.tan (d+e*x)^2)) x := by
  have hz := ((hasDerivAt_id' x).const_mul e).const_add d
  refine ((Real.hasDerivAt_tan hc).comp x hz).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  linear_combination -e * Real.sin_sq_add_cos_sq (d+e*x)

private theorem cot_derivative {d e x : ℝ} (hs : Real.sin (d+e*x) ≠ 0) :
    HasDerivAt (fun v => Real.cot (d+e*v)) (-e * (1 + Real.cot (d+e*x)^2)) x := by
  have hz := ((hasDerivAt_id' x).const_mul e).const_add d
  simp only [Real.cot_eq_cos_div_sin]
  refine (hz.cos.div hz.sin hs).congr_deriv ?_
  field_simp [hs]
  ring

open Lean.Parser.Tactic in
macro "read_exp_tan" loc:(location)? : tactic =>
  `(tactic| simp [rule, basis, poleSlope, arg, weight, rate,
    RealExponentialTrigPowers.add, RealExponentialTrigPowers.sub, RealExponentialTrigPowers.mul,
    RealExponentialTrigPowers.div, RealExponentialTrigPowers.b, RealExponentialTrigPowers.c,
    RealExponentialTrigPowers.e, RealExponentialTrigPowers.f,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, intValue_real_two, mul_ne_zero_iff] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cot : Bool)
    (hr : r.shape = .antiderivRec) (hx : r.x = "x") :
    (rule r cot).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E)
      (mul weight (.pow (basis cot) (.var "n"))) := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rule, hr, hx]
  cases cot <;> intro env hc x hF
  all_goals
    read_exp_tan at hc hF ⊢
    obtain ⟨hF0, he, hn⟩ := hc
    obtain ⟨hE, hP, hU⟩ := hF
    have hd₁ := hU.mono fun _ h => RealPowerIsDefined.sub_int h 1
    have hd₂ := hU.mono fun _ h => RealPowerIsDefined.sub_int h 2
    simp only [Int.cast_ofNat, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at hd₁ hd₂
    refine ⟨?_, fun Φ hI hJ => ⟨?_, ?_⟩⟩
    · simp [hE, hP, hd₁, hd₂]
    · simp [hE, hP, hd₁, hF0, he, hn]
    · have hD := weighted_exp (a := env "a") (b := env "b") (c := env "c") (x := x) hF0
      have hp := hP.self_of_nhds
      first
      | exact lower (tan_derivative hp) hD hU.self_of_nhds (mul_ne_zero he hn) hI hJ
      | simpa only [neg_mul] using lower (cot_derivative hp) hD hU.self_of_nhds (mul_ne_zero (neg_ne_zero.mpr he) hn) hI hJ

end RealExponentialTangentPowers

/-- Reduce the weighted real tan power without a complex exponential. -/
def rubi04_07_07Rule011ExpTimesTanPowerRewritingRealRecurrence : CalculusRule :=
  { RealExponentialTangentPowers.rule rubi04_07_07Rule011ExpTimesTanPowerRewriting false with
    id := "integration.rubi04_07_07Rule011ExpTimesTanPowerRewritingRealRecurrence" }

def rubi04_07_07Rule011ExpTimesTanPowerRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule011ExpTimesTanPowerRewritingRealRecurrence_holds_real :
    rubi04_07_07Rule011ExpTimesTanPowerRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule011ExpTimesTanPowerRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule011ExpTimesTanPowerRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTangentPowers.holds E rubi04_07_07Rule011ExpTimesTanPowerRewriting false rfl rfl⟩

/-- The input at `F=2`, `d=π/4`, `n=3`, `x=0` and all other parameters one is 2,
with derivative `2(log 2 + 6)`. -/
private theorem weighted_tan_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule011ExpTimesTanPowerRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then Real.pi / 4
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule011ExpTimesTanPowerRewritingRealRecurrence, rubi04_07_07Rule011ExpTimesTanPowerRewriting]
  read_exp_tan
  norm_num [RealPowerIsDefined, Real.tan_pi_div_four, Real.cot_eq_cos_div_sin,
    Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Reduce the weighted real cot power without a complex exponential. -/
def rubi04_07_07Rule012ExpTimesCotPowerRewritingRealRecurrence : CalculusRule :=
  { RealExponentialTangentPowers.rule rubi04_07_07Rule012ExpTimesCotPowerRewriting true with
    id := "integration.rubi04_07_07Rule012ExpTimesCotPowerRewritingRealRecurrence" }

def rubi04_07_07Rule012ExpTimesCotPowerRewritingRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_07_07Rule012ExpTimesCotPowerRewritingRealRecurrence_holds_real :
    rubi04_07_07Rule012ExpTimesCotPowerRewritingRealRecurrence.HoldsForAllExponentsWithHeads rubi04_07_07Rule012ExpTimesCotPowerRewritingRealRecurrence.heads .real :=
  ⟨by simp [rubi04_07_07Rule012ExpTimesCotPowerRewritingRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealExponentialTangentPowers.holds E rubi04_07_07Rule012ExpTimesCotPowerRewriting true rfl rfl⟩

/-- The input at `F=2`, `d=π/4`, `n=3`, `x=0` and all other parameters one is 2,
with derivative `2(log 2 − 6)`. -/
private theorem weighted_cot_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_07_07Rule012ExpTimesCotPowerRewritingRealRecurrence
    let env : String → ℝ := fun v => if v = "x" then 0 else if v = "d" then Real.pi / 4
      else if v = "F" then 2 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_07_07Rule012ExpTimesCotPowerRewritingRealRecurrence, rubi04_07_07Rule012ExpTimesCotPowerRewriting]
  read_exp_tan
  norm_num [RealPowerIsDefined, Real.tan_pi_div_four, Real.cot_eq_cos_div_sin,
    Real.sin_pi_div_four, Real.cos_pi_div_four]

end OSR.Rubi
