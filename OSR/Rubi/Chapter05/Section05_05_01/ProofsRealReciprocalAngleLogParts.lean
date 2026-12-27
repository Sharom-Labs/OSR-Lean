module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules011To034AndUnreleasedRules031To036
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.RealRootSigns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.Toolkit.RealInverseAngleLogParts

@[expose] public section
noncomputable section

/-! # Real reciprocal sine and cosine angles over an affine denominator -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealReciprocalAngleLogParts

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def inv (v : Expr) := Expr.pow v (.int (-1))
def sq (v : Expr) := Expr.pow v (.int 2)
def x := Expr.var "x"
def u := mul (.var "c") x
def d := add (.var "d") (mul (.var "e") x)
def angle (sine : Bool) := Expr.app1 (if sine then .arcsin else .arccos) (inv u)
def f (sine : Bool) := add (.var "a") (mul (.var "b") (angle sine))
def ell := Expr.app1 .ln (.app1 .abs d)
def kernel := mul (sq u) (.app2 .root (sub (.int 1) (sq (inv u))) (.int 2))
def coefficient (sine : Bool) := mul (if sine then .app1 .neg (.var "b") else .var "b") (.var "c")
def chart (r : CalculusRule) (sine : Bool) : CalculusRule :=
  { r with
    body := mul (f sine) (inv d)
    result := Expr.app2 .div (sub (mul (f sine) ell) (mul (coefficient sine) (.var "I1"))) (.var "e")
    integrals := [("I1", mul (inv kernel) ell)]
    offCutComplex := []
    description := "Integrate by parts with a real logarithm of the absolute affine denominator"
    conditions := [.ne (.var "e") (.int 0)] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem strict_bounds {c t : ℝ} (h₀ : ∀ᶠ v in 𝓝 t, c*v ≠ 0)
    (hl : ∀ᶠ v in 𝓝 t, -1 ≤ (c*v)⁻¹) (hu : ∀ᶠ v in 𝓝 t, (c*v)⁻¹ ≤ 1) :
    ∀ᶠ v in 𝓝 t, -1 < (c*v)⁻¹ ∧ (c*v)⁻¹ < 1 := by
  have hc : c ≠ 0 := (mul_ne_zero_iff.mp h₀.self_of_nhds).1
  have hder : HasDerivAt (fun v => c*v) c t := ((hasDerivAt_id' t).const_mul c).congr_deriv (mul_one _)
  have hp' := hder.inv h₀.self_of_nhds
  have hn : -c / (c*t)^2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero _ h₀.self_of_nhds)
  have h₁ : -1 < (c*t)⁻¹ := hl.self_of_nhds.lt_of_ne fun he =>
    hn ((show IsLocalMin (fun v => (c*v)⁻¹) t from hl.mono fun v hv => by simpa only [← he] using hv).hasDerivAt_eq_zero hp')
  have h₂ : (c*t)⁻¹ < 1 := hu.self_of_nhds.lt_of_ne fun he =>
    hn ((show IsLocalMax (fun v => (c*v)⁻¹) t from hu.mono fun v hv => by simpa only [he] using hv).hasDerivAt_eq_zero hp')
  exact ((hp'.continuousAt.eventually_const_lt h₁).and (hp'.continuousAt.eventually_lt_const h₂))

private theorem root_pos {z : ℝ} (hl : -1 < z) (hu : z < 1) : 0 < 1 - z^2 := by nlinarith

open Lean.Parser.Tactic in
macro "read_reciprocal_angle_log_parts" loc:(location)? : tactic =>
  `(tactic| simp [chart, u, d, x, angle, f, ell, kernel, coefficient, sq, inv,
    RealReciprocalAngleLogParts.mul, RealReciprocalAngleLogParts.add, RealReciprocalAngleLogParts.sub,
    DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, assignmentWithIntegralValues, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one, negative_one,
    real_root_two, real_root_defined_two, abs_pos, Real.log_abs, -mul_inv_rev, -mul_eq_zero, -inv_pow] $[$loc]?)

set_option hygiene false in
macro "finish_reciprocal_angle_log_parts" sine:term : tactic => `(tactic| (
  let U v := env "c"*v
  let D v := env "d"+env "e"*v
  let F v := env "a"+env "b"*(if $sine then Real.arcsin (U v)⁻¹ else Real.arccos (U v)⁻¹)
  let C := (if $sine then -env "b" else env "b")*env "c"
  let K v := (U v)^2*√(1-(U v)⁻¹^2)
  have h₀ : ∀ᶠ v in 𝓝 t, U v ≠ 0 := by tauto
  have hD : ∀ᶠ v in 𝓝 t, D v ≠ 0 := by tauto
  have hl : ∀ᶠ v in 𝓝 t, -1 ≤ (U v)⁻¹ := by tauto
  have hu : ∀ᶠ v in 𝓝 t, (U v)⁻¹ ≤ 1 := by tauto
  have hb := strict_bounds h₀ hl hu
  have hr := hb.mono fun _ hv => root_pos hv.1 hv.2
  have hK := (h₀.and hr).mono fun v hv => mul_ne_zero (pow_ne_zero 2 hv.1) (Real.sqrt_pos.2 hv.2).ne'
  have hU := ((hasDerivAt_id' t).const_mul (env "c")).congr_deriv (mul_one _)
  have hU' := hU.inv h₀.self_of_nhds
  have hL : (U t)⁻¹ ≠ -1 := ne_of_gt hb.self_of_nhds.1
  have hR : (U t)⁻¹ ≠ 1 := ne_of_lt hb.self_of_nhds.2
  have hF' : HasDerivAt F (C * (K t)⁻¹) t := by
    first
    | refine ((((Real.hasDerivAt_arcsin hL hR).comp t hU').const_mul (env "b")).const_add (env "a")).congr_deriv ?_
      simp [C,K,U, div_eq_mul_inv, mul_inv_rev] <;> ring
    | refine ((((Real.hasDerivAt_arccos hL hR).comp t hU').const_mul (env "b")).const_add (env "a")).congr_deriv ?_
      simp [C,K,U, div_eq_mul_inv, mul_inv_rev] <;> ring
  have hD' : HasDerivAt D (env "e") t := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d") |>.congr_deriv (mul_one _)
  have he : env "e" ≠ 0 := by
    have hh := hc (.ne (.var "e") (.int 0)) (by simp)
    read_reciprocal_angle_log_parts at hh
    exact hh
  have hr' := hb.mono fun v hv => show (|env "c"| * |v|)⁻¹ ≤ 1 by
    rw [← abs_mul, ← abs_inv]
    exact abs_le.mpr ⟨hv.1.le, hv.2.le⟩
  refine ⟨by tauto, fun Φ hI => ⟨by tauto, ?_⟩⟩
  simpa [F,D,C,K,U] using inverse_angle_log_parts hF' hD' hD.self_of_nhds he (Φ := Φ "I1") hI
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (sine : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r sine).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r sine).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases sine <;> intro env hc t hF <;> read_reciprocal_angle_log_parts at hF ⊢
  case false => finish_reciprocal_angle_log_parts false
  case true => finish_reciprocal_angle_log_parts true

end RealReciprocalAngleLogParts
/-- Use the real logarithmic primitive of the affine denominator. -/
def rubi05_05_01Rule011LinearInArcsecOverLinearReductionRealLogParts : CalculusRule :=
  { RealReciprocalAngleLogParts.chart rubi05_05_01Rule011LinearInArcsecOverLinearReduction false with id := "integration.rubi05_05_01Rule011LinearInArcsecOverLinearReductionRealLogParts" }

def rubi05_05_01Rule011LinearInArcsecOverLinearReductionRealLogParts.heads : List HeadSemantics := []

theorem rubi05_05_01Rule011LinearInArcsecOverLinearReductionRealLogParts_holds_real :
    rubi05_05_01Rule011LinearInArcsecOverLinearReductionRealLogParts.HoldsForAllExponentsWithHeads rubi05_05_01Rule011LinearInArcsecOverLinearReductionRealLogParts.heads .real :=
  ⟨by simp [rubi05_05_01Rule011LinearInArcsecOverLinearReductionRealLogParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealReciprocalAngleLogParts.holds E rubi05_05_01Rule011LinearInArcsecOverLinearReduction false rfl rfl⟩

/-- Use the real logarithmic primitive of the affine denominator. -/
def rubi05_05_01Rule012LinearInArccscOverLinearReductionRealLogParts : CalculusRule :=
  { RealReciprocalAngleLogParts.chart rubi05_05_01Rule012LinearInArccscOverLinearReduction true with id := "integration.rubi05_05_01Rule012LinearInArccscOverLinearReductionRealLogParts" }

def rubi05_05_01Rule012LinearInArccscOverLinearReductionRealLogParts.heads : List HeadSemantics := []

theorem rubi05_05_01Rule012LinearInArccscOverLinearReductionRealLogParts_holds_real :
    rubi05_05_01Rule012LinearInArccscOverLinearReductionRealLogParts.HoldsForAllExponentsWithHeads rubi05_05_01Rule012LinearInArccscOverLinearReductionRealLogParts.heads .real :=
  ⟨by simp [rubi05_05_01Rule012LinearInArccscOverLinearReductionRealLogParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealReciprocalAngleLogParts.holds E rubi05_05_01Rule012LinearInArccscOverLinearReduction true rfl rfl⟩

end OSR.Rubi
