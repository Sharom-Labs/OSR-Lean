module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules051To072AndUnreleasedRules071To072
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.RealDerivatives

@[expose] public section
noncomputable section

/-! # Real integration by parts for inverse hyperbolic angles of tangent or cotangent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealCircularHyperbolicAngleParts

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def sq (v : Expr) := Expr.pow v (.int 2)
def inv (v : Expr) := Expr.pow v (.int (-1))
def x := Expr.var "x"
def z := add (.var "a") (mul (.var "b") x)
def argument (inner : Bool) := add (.var "c") (mul (.var "d") (.app1 (if inner then .cot else .tan) z))
def angle (inner outer : Bool) : Expr :=
  .app1 .arctanh (if outer then inv (argument inner) else argument inner)
def phaseDen (inner : Bool) : Expr :=
  let S := Expr.app1 (if inner then .cos else .sin) z
  let C := Expr.app1 (if inner then .sin else .cos) z
  sub (sq C) (sq (add (mul (.var "c") C) (mul (.var "d") S)))
def slope (inner : Bool) : Expr :=
  let k := mul (.var "b") (.var "d")
  if inner then .app1 .neg k else k

def chart (r : CalculusRule) (inner outer : Bool) : CalculusRule :=
  { r with
    body := angle inner outer
    result := sub (mul x (angle inner outer)) (mul (slope inner) (.var "I1"))
    integrals := [("I1", mul x (inv (phaseDen inner)))]
    offCutComplex := []
    description := "Integrate by parts using the real rational trigonometric derivative of the inverse hyperbolic angle"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem arctanh_slope {w : ℝ → ℝ} {k t : ℝ} (h : HasDerivAt w k t)
    (hl : -1 < w t) (hu : w t < 1) :
    HasDerivAt (fun v => Real.artanh (w v)) (k / (1-(w t)^2)) t := by
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
    (RealDerivatives.hasStrictDerivAt_artanh hl hu).hasDerivAt.comp t h

private theorem square_ne_one {w : ℝ} (outer : Bool)
    (h : -1 < (if outer then w⁻¹ else w) ∧ (if outer then w⁻¹ else w) < 1) : 1-w^2 ≠ 0 := by
  intro he
  have h' : (w-1)*(w+1) = 0 := by linear_combination -he
  rcases mul_eq_zero.mp h' with hw | hw
  · have hw : w = 1 := by linarith
    simp [hw] at h
  · have hw : w = -1 := by linarith
    simp [hw] at h

private theorem arccoth_slope {w : ℝ → ℝ} {k t : ℝ} (h : HasDerivAt w k t) (hn : w t ≠ 0)
    (hl : -1 < (w t)⁻¹) (hu : (w t)⁻¹ < 1) :
    HasDerivAt (fun v => Real.artanh (w v)⁻¹) (k / (1-(w t)^2)) t := by
  refine (arctanh_slope (h.inv hn) hl hu).congr_deriv ?_
  change (-k/(w t)^2)/(1-(w t)⁻¹^2) = k/(1-(w t)^2)
  rw [div_div, inv_pow, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero 2 hn),
    show w t ^ 2 - 1 = -(1-w t^2) by ring, div_neg, neg_div, neg_neg]

private theorem cot_linear {a b t : ℝ} (hn : Real.sin (a+b*t) ≠ 0) :
    HasDerivAt (fun v => Real.cot (a+b*v)) (-b/(Real.sin (a+b*t))^2) t := by
  simp only [Real.cot_eq_cos_div_sin]
  have hz : HasDerivAt (fun v => a+b*v) b t := ((hasDerivAt_id' t).const_mul b).const_add a |>.congr_deriv (mul_one b)
  have h := (hz.cos.div hz.sin hn)
  refine h.congr_deriv ?_
  field_simp
  linear_combination -b * Real.sin_sq_add_cos_sq (a+b*t)

private theorem clear_denominator {S C c d : ℝ} (h : C ≠ 0) :
    C^2 * (1-(c+d*(S/C))^2) = C^2-(c*C+d*S)^2 := by
  field_simp

private theorem parts {A Φ : ℝ → ℝ} {t k D : ℝ} (hA : HasDerivAt A (k/D) t)
    (hI : HasDerivAt Φ (t * D⁻¹) t) :
    HasDerivAt (fun v => v*A v-k*Φ v) (A t) t := by
  refine (((hasDerivAt_id' t).fun_mul hA).fun_sub (hI.const_mul k)).congr_deriv ?_
  simp only [div_eq_mul_inv]
  ring

def linear := add (.var "e") (mul (.var "f") x)
def width := mul (.var "f") (add (.var "m") (.int 1))
def raised := Expr.pow linear (add (.var "m") (.int 1))
def weightedChart (r : CalculusRule) (inner outer : Bool) : CalculusRule :=
  { chart r inner outer with
    body := mul (.pow linear (.var "m")) (angle inner outer)
    result := sub (mul (mul raised (angle inner outer)) (inv width))
      (mul (mul (slope inner) (inv width)) (.var "I1"))
    integrals := [("I1", mul raised (inv (phaseDen inner)))]
    conditions := [.ne width (.int 0)] }

private theorem parts_deriv {A : ℝ → ℝ} {k D e f m t : ℝ}
    (hp : RealPowerIsDefined (e + f * t) m) (hwidth : f * (m + 1) ≠ 0)
    (hA : HasDerivAt A (k * D⁻¹) t) {Φ : ℝ → ℝ}
    (hΦ : HasDerivAt Φ ((e + f * t) ^ (m + 1) * D⁻¹) t) :
    HasDerivAt (fun x => (e + f * x) ^ (m + 1) * A x * (f * (m + 1))⁻¹ +
      (-k * (f * (m + 1))⁻¹) * Φ x) ((e + f * t) ^ m * A t) t := by
  have K := PowerDerivativeLaws.real
  have hL : HasDerivAt (fun x => e + f * x) f t := ((hasDerivAt_id' t).const_mul f).const_add e |>.congr_deriv (mul_one f)
  have hpow := K.defined_of_eq_add_int 1 hp (by push_cast; rfl : m + 1 = m + (↑(1 : ℤ) : ℝ))
  have hD := K.hasDerivAt_comp_div (f := fun x => e + f * x) hpow hL
  change HasDerivAt (fun x => (e + f * x) ^ (m + 1)) _ t at hD
  rw [K.pow_eq_pow_mul_of_eq_add_nat (K.ne_zero _ _ hp) (m + 1) m 1 (by push_cast; rfl)] at hD
  have hd : HasDerivAt (fun x => (e + f * x) ^ (m + 1)) (f * (m + 1) * (e + f * t) ^ m) t := by
    refine hD.congr_deriv ?_
    simp only [PowerExtension.real, pow_one, div_eq_mul_inv]
    field_simp [K.ne_zero _ _ hp]
  refine (((hd.fun_mul hA).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  change (_ + _) * (f * (m + 1))⁻¹ + _ = _
  rw [add_mul]
  have hcancel : f * (m + 1) * (e + f * t) ^ m * A t * (f * (m + 1))⁻¹ = (e + f * t) ^ m * A t := by
    calc
      _ = ((e + f * t) ^ m * A t) * ((f * (m + 1)) * (f * (m + 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hwidth, mul_one]
  rw [hcancel]
  ring

open Lean.Parser.Tactic in
macro "read_circular_hyperbolic_angle_parts" loc:(location)? : tactic =>
  `(tactic| simp [weightedChart, linear, raised, width, chart, z, phaseDen, angle, argument, slope, x, sq, inv,
    RealCircularHyperbolicAngleParts.mul, RealCircularHyperbolicAngleParts.add, RealCircularHyperbolicAngleParts.sub,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one, negative_one,
    Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

set_option hygiene false in
macro "finish_circular_hyperbolic_angle_parts" "(" cotInner:term "," cotOuter:term ")" : tactic => `(tactic| (
  let z v := env "a"+env "b"*v
  let S v := if $cotInner then Real.cos (z v) else Real.sin (z v)
  let C v := if $cotInner then Real.sin (z v) else Real.cos (z v)
  let R v := if $cotInner then Real.cot (z v) else Real.tan (z v)
  let w v := env "c"+env "d"*R v
  let D v := (C v)^2-(env "c"*C v+env "d"*S v)^2
  let k := if $cotInner then -(env "b"*env "d") else env "b"*env "d"
  let P v := if $cotOuter then (w v)⁻¹ else w v
  have hC : ∀ᶠ v in 𝓝 t, C v ≠ 0 := by
    dsimp [C,z]
    tauto
  have hLo : ∀ᶠ v in 𝓝 t, -1 < P v := by
    simp [P,w,R,z,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin, -eventually_and]
    tauto
  have hHi : ∀ᶠ v in 𝓝 t, P v < 1 := by
    simp [P,w,R,z,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin, -eventually_and]
    tauto
  have hDz (v : ℝ) (hv : C v ≠ 0) : D v = (C v)^2*(1-(w v)^2) := by
    rw [show w v = env "c"+env "d"*(S v/C v) by simp [w,R,S,C,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]]
    exact (clear_denominator hv).symm
  have hD : ∀ᶠ v in 𝓝 t, D v ≠ 0 := (hC.and (hLo.and hHi)).mono fun v hv => by
    rw [hDz v hv.1]
    exact mul_ne_zero (pow_ne_zero _ hv.1) (square_ne_one $cotOuter hv.2)
  have hz : HasDerivAt z (env "b") t := ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a") |>.congr_deriv (mul_one _)
  have hR : HasDerivAt R ((if $cotInner then -env "b" else env "b")/(C t)^2) t := by
    first
    | exact cot_linear hC.self_of_nhds
    | exact ((Real.hasDerivAt_tan hC.self_of_nhds).comp t hz).congr_deriv (by dsimp [C]; ring)
  have hW : HasDerivAt w (env "d"*((if $cotInner then -env "b" else env "b")/(C t)^2)) t :=
    (hR.const_mul (env "d")).const_add (env "c")
  have hzSign : $cotOuter = true → w t ≠ 0 := by
    intro h
    first
    | contradiction
    | have hh : ∀ᶠ v in 𝓝 t, w v ≠ 0 := by
        simp [w,R,z,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin, -eventually_and]
        tauto
      exact hh.self_of_nhds
  have hA : HasDerivAt (fun v => Real.artanh (P v)) (k/D t) t := by
    first
    | refine (arccoth_slope hW (hzSign rfl) hLo.self_of_nhds hHi.self_of_nhds).congr_deriv ?_
      rw [hDz t hC.self_of_nhds]; simp only [k, ite_true, ite_false, Bool.false_eq_true, mul_div_assoc, div_div, neg_div] <;> ring
    | refine (arctanh_slope hW hLo.self_of_nhds hHi.self_of_nhds).congr_deriv ?_
      rw [hDz t hC.self_of_nhds]; simp only [k, ite_true, ite_false, Bool.false_eq_true, mul_div_assoc, div_div, neg_div] <;> ring
  first
  | refine ⟨hD, fun Φ hI => ⟨hF, ?_⟩⟩
    simpa [z,S,C,R,w,D,k,P,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin] using parts hA hI
  | have hP := hF.1.mono fun _ hv => PowerDerivativeLaws.real.defined_of_eq_add_int 1 hv
      (by push_cast; rfl : env "m" + 1 = env "m" + (↑(1 : ℤ) : ℝ))
    have hWidth : env "f" * (env "m" + 1) ≠ 0 := by
      have hh := hc (.ne width (.int 0)) (by simp)
      simpa [width, RealCircularHyperbolicAngleParts.mul, RealCircularHyperbolicAngleParts.add,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, -mul_eq_zero] using hh
    refine ⟨⟨hP,hD⟩, fun Φ hI => ⟨?_, ?_⟩⟩
    · tauto
    · have H := parts_deriv hF.1.self_of_nhds hWidth
        (by simpa only [div_eq_mul_inv] using hA) (Φ := Φ "I1") (by simpa [D,C,S,z] using hI)
      simpa [z,S,C,R,w,D,k,P,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin, sub_eq_add_neg,
        neg_mul, mul_assoc, -mul_inv_rev] using H
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (inner outer : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r inner outer).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r inner outer).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases inner <;> cases outer <;> intro env _ t hF
  all_goals read_circular_hyperbolic_angle_parts at hF ⊢
  case false.false => finish_circular_hyperbolic_angle_parts (false, false)
  case false.true => finish_circular_hyperbolic_angle_parts (false, true)
  case true.false => finish_circular_hyperbolic_angle_parts (true, false)
  case true.true => finish_circular_hyperbolic_angle_parts (true, true)

private theorem weighted_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (inner outer : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (weightedChart r inner outer).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (weightedChart r inner outer).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, weightedChart, chart, hs, hx]
  cases inner <;> cases outer <;> intro env hc t hF
  all_goals read_circular_hyperbolic_angle_parts at hF ⊢
  case false.false => finish_circular_hyperbolic_angle_parts (false, false)
  case false.true => finish_circular_hyperbolic_angle_parts (false, true)
  case true.false => finish_circular_hyperbolic_angle_parts (true, false)
  case true.true => finish_circular_hyperbolic_angle_parts (true, true)

end RealCircularHyperbolicAngleParts

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule051ArctanhOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.chart rubi07_03_07Rule051ArctanhOfLinearInTanReduction false false with id := "integration.rubi07_03_07Rule051ArctanhOfLinearInTanReductionRealDerivativeParts" }

def rubi07_03_07Rule051ArctanhOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule051ArctanhOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule051ArctanhOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule051ArctanhOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule051ArctanhOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.holds E rubi07_03_07Rule051ArctanhOfLinearInTanReduction false false rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule052ArccothOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.chart rubi07_03_07Rule052ArccothOfLinearInTanReduction false true with id := "integration.rubi07_03_07Rule052ArccothOfLinearInTanReductionRealDerivativeParts" }

def rubi07_03_07Rule052ArccothOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule052ArccothOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule052ArccothOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule052ArccothOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule052ArccothOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.holds E rubi07_03_07Rule052ArccothOfLinearInTanReduction false true rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule053ArctanhOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.chart rubi07_03_07Rule053ArctanhOfLinearInCotReduction true false with id := "integration.rubi07_03_07Rule053ArctanhOfLinearInCotReductionRealDerivativeParts" }

def rubi07_03_07Rule053ArctanhOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule053ArctanhOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule053ArctanhOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule053ArctanhOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule053ArctanhOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.holds E rubi07_03_07Rule053ArctanhOfLinearInCotReduction true false rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule054ArccothOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.chart rubi07_03_07Rule054ArccothOfLinearInCotReduction true true with id := "integration.rubi07_03_07Rule054ArccothOfLinearInCotReductionRealDerivativeParts" }

def rubi07_03_07Rule054ArccothOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule054ArccothOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule054ArccothOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule054ArccothOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule054ArccothOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.holds E rubi07_03_07Rule054ArccothOfLinearInCotReduction true true rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule055ArctanhOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.chart rubi07_03_07Rule055ArctanhOfLinearInTanReduction false false with id := "integration.rubi07_03_07Rule055ArctanhOfLinearInTanReductionRealDerivativeParts" }

def rubi07_03_07Rule055ArctanhOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule055ArctanhOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule055ArctanhOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule055ArctanhOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule055ArctanhOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.holds E rubi07_03_07Rule055ArctanhOfLinearInTanReduction false false rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule056ArccothOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.chart rubi07_03_07Rule056ArccothOfLinearInTanReduction false true with id := "integration.rubi07_03_07Rule056ArccothOfLinearInTanReductionRealDerivativeParts" }

def rubi07_03_07Rule056ArccothOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule056ArccothOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule056ArccothOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule056ArccothOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule056ArccothOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.holds E rubi07_03_07Rule056ArccothOfLinearInTanReduction false true rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule057ArctanhOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.chart rubi07_03_07Rule057ArctanhOfLinearInCotReduction true false with id := "integration.rubi07_03_07Rule057ArctanhOfLinearInCotReductionRealDerivativeParts" }

def rubi07_03_07Rule057ArctanhOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule057ArctanhOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule057ArctanhOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule057ArctanhOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule057ArctanhOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.holds E rubi07_03_07Rule057ArctanhOfLinearInCotReduction true false rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule058ArccothOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.chart rubi07_03_07Rule058ArccothOfLinearInCotReduction true true with id := "integration.rubi07_03_07Rule058ArccothOfLinearInCotReductionRealDerivativeParts" }

def rubi07_03_07Rule058ArccothOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule058ArccothOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule058ArccothOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule058ArccothOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule058ArccothOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.holds E rubi07_03_07Rule058ArccothOfLinearInCotReduction true true rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.weightedChart rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction false false with id := "integration.rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts" }

def rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.weighted_holds E rubi07_03_07Rule059LinearPowerTimesArctanhOfLinearInTanReduction false false rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.weightedChart rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction false true with id := "integration.rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts" }

def rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.weighted_holds E rubi07_03_07Rule060LinearPowerTimesArccothOfLinearInTanReduction false true rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.weightedChart rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction true false with id := "integration.rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts" }

def rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.weighted_holds E rubi07_03_07Rule061LinearPowerTimesArctanhOfLinearInCotReduction true false rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.weightedChart rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction true true with id := "integration.rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts" }

def rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.weighted_holds E rubi07_03_07Rule062LinearPowerTimesArccothOfLinearInCotReduction true true rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.weightedChart rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction false false with id := "integration.rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts" }

def rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.weighted_holds E rubi07_03_07Rule063LinearPowerTimesArctanhOfLinearInTanReduction false false rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.weightedChart rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction false true with id := "integration.rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts" }

def rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.weighted_holds E rubi07_03_07Rule064LinearPowerTimesArccothOfLinearInTanReduction false true rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.weightedChart rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction true false with id := "integration.rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts" }

def rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.weighted_holds E rubi07_03_07Rule065LinearPowerTimesArctanhOfLinearInCotReduction true false rfl rfl⟩

/-- Use the real inverse hyperbolic angle derivative in the by-parts remainder. -/
def rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularHyperbolicAngleParts.weightedChart rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction true true with id := "integration.rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts" }

def rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularHyperbolicAngleParts.weighted_holds E rubi07_03_07Rule066LinearPowerTimesArccothOfLinearInCotReduction true true rfl rfl⟩

end OSR.Rubi
