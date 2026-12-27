module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Real integration by parts for inverse angles of tangent or cotangent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealCircularAngleParts

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def sq (v : Expr) := Expr.pow v (.int 2)
def inv (v : Expr) := Expr.pow v (.int (-1))
def x := Expr.var "x"
def z := add (.var "a") (mul (.var "b") x)
def argument (inner : Bool) := add (.var "c") (mul (.var "d") (.app1 (if inner then .cot else .tan) z))
def angle (inner outer : Bool) : Expr :=
  .app1 .arctan (if outer then inv (argument inner) else argument inner)
def phaseDen (inner : Bool) : Expr :=
  let S := Expr.app1 (if inner then .cos else .sin) z
  let C := Expr.app1 (if inner then .sin else .cos) z
  add (sq C) (sq (add (mul (.var "c") C) (mul (.var "d") S)))
def slope (inner outer : Bool) : Expr :=
  let k := mul (.var "b") (.var "d")
  if inner = outer then k else .app1 .neg k

def chart (r : CalculusRule) (inner outer : Bool) : CalculusRule :=
  { r with
    body := angle inner outer
    result := sub (mul x (angle inner outer)) (mul (slope inner outer) (.var "I1"))
    integrals := [("I1", mul x (inv (phaseDen inner)))]
    offCutComplex := []
    description := "Integrate by parts using the real rational trigonometric derivative"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem arctan_slope {w : ℝ → ℝ} {k t : ℝ} (h : HasDerivAt w k t) :
    HasDerivAt (fun v => Real.arctan (w v)) (k / (1+(w t)^2)) t := by
  exact ((Real.hasDerivAt_arctan (w t)).comp t h).congr_deriv (by rw [div_eq_mul_inv, one_mul, mul_comm, div_eq_mul_inv])

private theorem arccot_slope {w : ℝ → ℝ} {k t : ℝ} (h : HasDerivAt w k t) (hn : w t ≠ 0) :
    HasDerivAt (fun v => Real.arctan (w v)⁻¹) (-k / (1+(w t)^2)) t := by
  refine (arctan_slope (h.inv hn)).congr_deriv ?_
  change (-k/(w t)^2)/(1+(w t)⁻¹^2) = -k/(1+(w t)^2)
  have h1 : 1 + (w t)⁻¹ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + w t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private theorem cot_linear {a b t : ℝ} (hn : Real.sin (a+b*t) ≠ 0) :
    HasDerivAt (fun v => Real.cot (a+b*v)) (-b/(Real.sin (a+b*t))^2) t := by
  simp only [Real.cot_eq_cos_div_sin]
  have hz : HasDerivAt (fun v => a+b*v) b t := ((hasDerivAt_id' t).const_mul b).const_add a |>.congr_deriv (mul_one b)
  have h := (hz.cos.div hz.sin hn)
  refine h.congr_deriv ?_
  field_simp
  linear_combination -b * Real.sin_sq_add_cos_sq (a+b*t)

private theorem clear_denominator {S C c d : ℝ} (h : C ≠ 0) :
    C^2 * (1+(c+d*(S/C))^2) = C^2+(c*C+d*S)^2 := by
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
      (mul (mul (slope inner outer) (inv width)) (.var "I1"))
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
macro "read_circular_angle_parts" loc:(location)? : tactic =>
  `(tactic| simp [weightedChart, linear, raised, width, chart, z, phaseDen, angle, argument, slope, x, sq, inv,
    RealCircularAngleParts.mul, RealCircularAngleParts.add, RealCircularAngleParts.sub,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one, negative_one,
    Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

set_option hygiene false in
macro "finish_circular_angle_parts" "(" cotInner:term "," cotOuter:term ")" : tactic => `(tactic| (
  let z v := env "a"+env "b"*v
  let S v := if $cotInner then Real.cos (z v) else Real.sin (z v)
  let C v := if $cotInner then Real.sin (z v) else Real.cos (z v)
  let R v := if $cotInner then Real.cot (z v) else Real.tan (z v)
  let w v := env "c"+env "d"*R v
  let D v := (C v)^2+(env "c"*C v+env "d"*S v)^2
  let k := if $cotInner = $cotOuter then env "b"*env "d" else -(env "b"*env "d")
  have hC : ∀ᶠ v in 𝓝 t, C v ≠ 0 := by first | exact hF | exact hF.1 | exact hF.2 | exact hF.2.1
  have hD := hC.mono fun v hv => show D v ≠ 0 by dsimp [D]; positivity
  have hz : HasDerivAt z (env "b") t := ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a") |>.congr_deriv (mul_one _)
  have hR : HasDerivAt R ((if $cotInner then -env "b" else env "b")/(C t)^2) t := by
    first
    | exact cot_linear hC.self_of_nhds
    | exact ((Real.hasDerivAt_tan hC.self_of_nhds).comp t hz).congr_deriv (by dsimp [C]; ring)
  have hW : HasDerivAt w (env "d"*((if $cotInner then -env "b" else env "b")/(C t)^2)) t :=
    (hR.const_mul (env "d")).const_add (env "c")
  have hDz : D t = (C t)^2*(1+(w t)^2) := by
    rw [show w t = env "c"+env "d"*(S t/C t) by simp [w,R,S,C,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin]]
    exact (clear_denominator hC.self_of_nhds).symm
  have hzSign : $cotOuter = true → w t ≠ 0 := by
    intro h
    first
    | simpa [w,R,z,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin] using hF.2.self_of_nhds
    | simpa [w,R,z,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin] using hF.2.2.self_of_nhds
    | cases h
  have hA : HasDerivAt (fun v => Real.arctan (if $cotOuter then (w v)⁻¹ else w v)) (k/D t) t := by
    simp only [ite_true, ite_false, Bool.false_eq_true]
    first
    | refine (arccot_slope hW (hzSign rfl)).congr_deriv ?_
      rw [hDz]; simp only [k, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, mul_div_assoc, div_div, neg_div] <;> ring
    | refine (arctan_slope hW).congr_deriv ?_
      rw [hDz]; simp only [k, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, mul_div_assoc, div_div, neg_div] <;> ring
  first
  | refine ⟨hD, fun Φ hI => ⟨hF, ?_⟩⟩
    simpa [z,S,C,R,w,D,k,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin] using parts hA hI
  | have hP := hF.1.mono fun _ hv => PowerDerivativeLaws.real.defined_of_eq_add_int 1 hv
      (by push_cast; rfl : env "m" + 1 = env "m" + (↑(1 : ℤ) : ℝ))
    have hWidth : env "f" * (env "m" + 1) ≠ 0 := by
      have hh := hc (.ne width (.int 0)) (by simp)
      simpa [width, RealCircularAngleParts.mul, RealCircularAngleParts.add,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, -mul_eq_zero] using hh
    refine ⟨⟨hP,hD⟩, fun Φ hI => ⟨?_, ?_⟩⟩
    · first | exact ⟨⟨hP,hF.2⟩, hWidth⟩ | exact ⟨hP, hF.2, hWidth⟩
    · have H := parts_deriv hF.1.self_of_nhds hWidth
        (by simpa only [div_eq_mul_inv] using hA) (Φ := Φ "I1") (by simpa [D,C,S,z] using hI)
      simpa [z,S,C,R,w,D,k,Real.tan_eq_sin_div_cos,Real.cot_eq_cos_div_sin, sub_eq_add_neg,
        neg_mul, mul_assoc, -mul_inv_rev] using H
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (inner outer : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r inner outer).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r inner outer).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases inner <;> cases outer <;> intro env _ t hF
  all_goals read_circular_angle_parts at hF ⊢
  case false.false => finish_circular_angle_parts (false, false)
  case false.true => finish_circular_angle_parts (false, true)
  case true.false => finish_circular_angle_parts (true, false)
  case true.true => finish_circular_angle_parts (true, true)

private theorem weighted_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (inner outer : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (weightedChart r inner outer).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (weightedChart r inner outer).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, weightedChart, chart, hs, hx]
  cases inner <;> cases outer <;> intro env hc t hF
  all_goals read_circular_angle_parts at hF ⊢
  case false.false => finish_circular_angle_parts (false, false)
  case false.true => finish_circular_angle_parts (false, true)
  case true.false => finish_circular_angle_parts (true, false)
  case true.true => finish_circular_angle_parts (true, true)

end RealCircularAngleParts

/-- Integrate by parts with the full real derivative and a denominator that is a sum of squares. -/
def rubi05_03_07Rule029ArctanOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.chart rubi05_03_07Rule029ArctanOfLinearInTanReduction false false with id := "integration.rubi05_03_07Rule029ArctanOfLinearInTanReductionRealDerivativeParts" }

def rubi05_03_07Rule029ArctanOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule029ArctanOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule029ArctanOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule029ArctanOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule029ArctanOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.holds E rubi05_03_07Rule029ArctanOfLinearInTanReduction false false rfl rfl⟩


/-- Integrate by parts with the full real derivative and a denominator that is a sum of squares. -/
def rubi05_03_07Rule030ArccotOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.chart rubi05_03_07Rule030ArccotOfLinearInTanReduction false true with id := "integration.rubi05_03_07Rule030ArccotOfLinearInTanReductionRealDerivativeParts" }

def rubi05_03_07Rule030ArccotOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule030ArccotOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule030ArccotOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule030ArccotOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule030ArccotOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.holds E rubi05_03_07Rule030ArccotOfLinearInTanReduction false true rfl rfl⟩


/-- Integrate by parts with the full real derivative and a denominator that is a sum of squares. -/
def rubi05_03_07Rule031ArctanOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.chart rubi05_03_07Rule031ArctanOfLinearInCotReduction true false with id := "integration.rubi05_03_07Rule031ArctanOfLinearInCotReductionRealDerivativeParts" }

def rubi05_03_07Rule031ArctanOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule031ArctanOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule031ArctanOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule031ArctanOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule031ArctanOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.holds E rubi05_03_07Rule031ArctanOfLinearInCotReduction true false rfl rfl⟩


/-- Integrate by parts with the full real derivative and a denominator that is a sum of squares. -/
def rubi05_03_07Rule032ArccotOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.chart rubi05_03_07Rule032ArccotOfLinearInCotReduction true true with id := "integration.rubi05_03_07Rule032ArccotOfLinearInCotReductionRealDerivativeParts" }

def rubi05_03_07Rule032ArccotOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule032ArccotOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule032ArccotOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule032ArccotOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule032ArccotOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.holds E rubi05_03_07Rule032ArccotOfLinearInCotReduction true true rfl rfl⟩


/-- Integrate by parts with the full real derivative and a denominator that is a sum of squares. -/
def rubi05_03_07Rule033ArctanOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.chart rubi05_03_07Rule033ArctanOfLinearInTanReduction false false with id := "integration.rubi05_03_07Rule033ArctanOfLinearInTanReductionRealDerivativeParts" }

def rubi05_03_07Rule033ArctanOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule033ArctanOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule033ArctanOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule033ArctanOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule033ArctanOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.holds E rubi05_03_07Rule033ArctanOfLinearInTanReduction false false rfl rfl⟩


/-- Integrate by parts with the full real derivative and a denominator that is a sum of squares. -/
def rubi05_03_07Rule034ArccotOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.chart rubi05_03_07Rule034ArccotOfLinearInTanReduction false true with id := "integration.rubi05_03_07Rule034ArccotOfLinearInTanReductionRealDerivativeParts" }

def rubi05_03_07Rule034ArccotOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule034ArccotOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule034ArccotOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule034ArccotOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule034ArccotOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.holds E rubi05_03_07Rule034ArccotOfLinearInTanReduction false true rfl rfl⟩


/-- Integrate by parts with the full real derivative and a denominator that is a sum of squares. -/
def rubi05_03_07Rule035ArctanOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.chart rubi05_03_07Rule035ArctanOfLinearInCotReduction true false with id := "integration.rubi05_03_07Rule035ArctanOfLinearInCotReductionRealDerivativeParts" }

def rubi05_03_07Rule035ArctanOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule035ArctanOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule035ArctanOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule035ArctanOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule035ArctanOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.holds E rubi05_03_07Rule035ArctanOfLinearInCotReduction true false rfl rfl⟩


/-- Integrate by parts with the full real derivative and a denominator that is a sum of squares. -/
def rubi05_03_07Rule036ArccotOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.chart rubi05_03_07Rule036ArccotOfLinearInCotReduction true true with id := "integration.rubi05_03_07Rule036ArccotOfLinearInCotReductionRealDerivativeParts" }

def rubi05_03_07Rule036ArccotOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule036ArccotOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule036ArccotOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule036ArccotOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule036ArccotOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.holds E rubi05_03_07Rule036ArccotOfLinearInCotReduction true true rfl rfl⟩

/-- Both real inner tangents are defined and nonzero at π/4. -/
private theorem tangent_example : Real.tan (Real.pi/4) = 1 ∧ Real.cot (Real.pi/4) = 1 := by
  simp [Real.tan_pi_div_four, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four,
    Real.cos_pi_div_four, show (√2 : ℝ)/2 ≠ 0 by positivity]

/-- Integrate by parts with the affine power and the full real angle derivative. -/
def rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.weightedChart rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction false false with id := "integration.rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts" }

def rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.weighted_holds E rubi05_03_07Rule037LinearPowerTimesArctanOfLinearInTanReduction false false rfl rfl⟩

/-- Integrate by parts with the affine power and the full real angle derivative. -/
def rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.weightedChart rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction false true with id := "integration.rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts" }

def rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.weighted_holds E rubi05_03_07Rule038LinearPowerTimesArccotOfLinearInTanReduction false true rfl rfl⟩

/-- Integrate by parts with the affine power and the full real angle derivative. -/
def rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.weightedChart rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction true false with id := "integration.rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts" }

def rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.weighted_holds E rubi05_03_07Rule039LinearPowerTimesArctanOfLinearInCotReduction true false rfl rfl⟩

/-- Integrate by parts with the affine power and the full real angle derivative. -/
def rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.weightedChart rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction true true with id := "integration.rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts" }

def rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.weighted_holds E rubi05_03_07Rule040LinearPowerTimesArccotOfLinearInCotReduction true true rfl rfl⟩

/-- Integrate by parts with the affine power and the full real angle derivative. -/
def rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.weightedChart rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction false false with id := "integration.rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts" }

def rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.weighted_holds E rubi05_03_07Rule041LinearPowerTimesArctanOfLinearInTanReduction false false rfl rfl⟩

/-- Integrate by parts with the affine power and the full real angle derivative. -/
def rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.weightedChart rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction false true with id := "integration.rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts" }

def rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.weighted_holds E rubi05_03_07Rule042LinearPowerTimesArccotOfLinearInTanReduction false true rfl rfl⟩

/-- Integrate by parts with the affine power and the full real angle derivative. -/
def rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.weightedChart rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction true false with id := "integration.rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts" }

def rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.weighted_holds E rubi05_03_07Rule043LinearPowerTimesArctanOfLinearInCotReduction true false rfl rfl⟩

/-- Integrate by parts with the affine power and the full real angle derivative. -/
def rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts : CalculusRule :=
  { RealCircularAngleParts.weightedChart rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction true true with id := "integration.rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts" }

def rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealCircularAngleParts.weighted_holds E rubi05_03_07Rule044LinearPowerTimesArccotOfLinearInCotReduction true true rfl rfl⟩

end OSR.Rubi
