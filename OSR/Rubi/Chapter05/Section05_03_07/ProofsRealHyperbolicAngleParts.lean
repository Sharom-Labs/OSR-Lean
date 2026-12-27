module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.HyperbolicDerivatives

@[expose] public section
noncomputable section

/-! # Real integration by parts for inverse angles of hyperbolic tangent or cotangent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealHyperbolicAngleParts

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def sq (v : Expr) := Expr.pow v (.int 2)
def inv (v : Expr) := Expr.pow v (.int (-1))
def x := Expr.var "x"
def z := add (.var "a") (mul (.var "b") x)
def argument (inner : Bool) := add (.var "c") (mul (.var "d") (.app1 (if inner then .coth else .tanh) z))
def angle (inner outer : Bool) : Expr :=
  .app1 .arctan (if outer then inv (argument inner) else argument inner)
def phaseDen (inner : Bool) : Expr :=
  let S := Expr.app1 (if inner then .cosh else .sinh) z
  let C := Expr.app1 (if inner then .sinh else .cosh) z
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
    description := "Integrate by parts using the real hyperbolic derivative"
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
macro "read_hyperbolic_angle_parts" loc:(location)? : tactic =>
  `(tactic| simp [weightedChart, linear, raised, width, chart, z, phaseDen, angle, argument, slope, x, sq, inv,
    RealHyperbolicAngleParts.mul, RealHyperbolicAngleParts.add, RealHyperbolicAngleParts.sub,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one, negative_one,
    Real.tanh_eq_sinh_div_cosh, RealFunctions.coth, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

set_option hygiene false in
macro "finish_hyperbolic_angle_parts" "(" cotInner:term "," cotOuter:term ")" : tactic => `(tactic| (
  let z v := env "a"+env "b"*v
  let S v := if $cotInner then Real.cosh (z v) else Real.sinh (z v)
  let C v := if $cotInner then Real.sinh (z v) else Real.cosh (z v)
  let R v := if $cotInner then RealFunctions.coth (z v) else Real.tanh (z v)
  let w v := env "c"+env "d"*R v
  let D v := (C v)^2+(env "c"*C v+env "d"*S v)^2
  let k := if $cotInner = $cotOuter then env "b"*env "d" else -(env "b"*env "d")
  have hC : ∀ᶠ v in 𝓝 t, C v ≠ 0 := by
    first
    | exact Filter.Eventually.of_forall fun v => (Real.cosh_pos (z v)).ne'
    | simpa [C,z] using hF
    | simpa [C,z] using hF.1
    | simpa [C,z] using hF.2
    | simpa [C,z] using hF.2.1
  have hD := hC.mono fun v hv => show D v ≠ 0 by dsimp [D]; positivity
  have hR : HasDerivAt R ((if $cotInner then -env "b" else env "b")/(C t)^2) t := by
    first
    | exact hasDerivAt_coth_linear (env "a") (env "b") t hC.self_of_nhds
    | exact hasDerivAt_tanh_linear (env "a") (env "b") t
  have hW : HasDerivAt w (env "d"*((if $cotInner then -env "b" else env "b")/(C t)^2)) t :=
    (hR.const_mul (env "d")).const_add (env "c")
  have hDz : D t = (C t)^2*(1+(w t)^2) := by
    rw [show w t = env "c"+env "d"*(S t/C t) by simp [w,R,S,C,Real.tanh_eq_sinh_div_cosh,RealFunctions.coth]]
    exact (clear_denominator hC.self_of_nhds).symm
  have hzSign : $cotOuter = true → w t ≠ 0 := by
    intro h
    first
    | contradiction
    | simpa [w,R,z,Real.tanh_eq_sinh_div_cosh,RealFunctions.coth] using hF.2.self_of_nhds
    | simpa [w,R,z,Real.tanh_eq_sinh_div_cosh,RealFunctions.coth] using hF.2.2.self_of_nhds
    | simpa [w,R,z,Real.tanh_eq_sinh_div_cosh,RealFunctions.coth] using hF.self_of_nhds
    | cases h
  have hA : HasDerivAt (fun v => Real.arctan (if $cotOuter then (w v)⁻¹ else w v)) (k/D t) t := by
    simp only [ite_true, ite_false, Bool.false_eq_true]
    first
    | refine (arccot_slope hW (hzSign rfl)).congr_deriv ?_
      rw [hDz]; simp only [k, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, mul_div_assoc, div_div, neg_div] <;> ring
    | refine (arctan_slope hW).congr_deriv ?_
      rw [hDz]; simp only [k, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, mul_div_assoc, div_div, neg_div] <;> ring
  first
  | refine ⟨hD, fun Φ hI => ?_⟩
    have H := parts hA hI
    first
    | simpa [z,S,C,R,w,D,k,Real.tanh_eq_sinh_div_cosh,RealFunctions.coth] using H
    | refine ⟨hF, ?_⟩
      simpa [z,S,C,R,w,D,k,Real.tanh_eq_sinh_div_cosh,RealFunctions.coth] using H
  | have hPower : ∀ᶠ v in 𝓝 t, RealPowerIsDefined (env "e" + env "f" * v) (env "m") := by
      first | exact hF | exact hF.1
    have hP := hPower.mono fun _ hv => PowerDerivativeLaws.real.defined_of_eq_add_int 1 hv
      (by push_cast; rfl : env "m" + 1 = env "m" + (↑(1 : ℤ) : ℝ))
    have hWidth : env "f" * (env "m" + 1) ≠ 0 := by
      have hh := hc (.ne width (.int 0)) (by simp)
      simpa [width, RealHyperbolicAngleParts.mul, RealHyperbolicAngleParts.add,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, -mul_eq_zero] using hh
    refine ⟨⟨hP,hD⟩, fun Φ hI => ⟨?_, ?_⟩⟩
    · first | exact ⟨⟨hP,hF.2⟩, hWidth⟩ | exact ⟨hP, hF.2, hWidth⟩ | exact ⟨hP, hWidth⟩
    · have H := parts_deriv hPower.self_of_nhds hWidth
        (by simpa only [div_eq_mul_inv] using hA) (Φ := Φ "I1") (by simpa [D,C,S,z] using hI)
      simpa [z,S,C,R,w,D,k,Real.tanh_eq_sinh_div_cosh,RealFunctions.coth, sub_eq_add_neg,
        neg_mul, mul_assoc, -mul_inv_rev] using H
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (inner outer : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r inner outer).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r inner outer).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases inner <;> cases outer <;> intro env _ t hF
  all_goals read_hyperbolic_angle_parts at hF ⊢
  case false.false => finish_hyperbolic_angle_parts (false, false)
  case false.true => finish_hyperbolic_angle_parts (false, true)
  case true.false => finish_hyperbolic_angle_parts (true, false)
  case true.true => finish_hyperbolic_angle_parts (true, true)

private theorem weighted_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (inner outer : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (weightedChart r inner outer).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (weightedChart r inner outer).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, weightedChart, chart, hs, hx]
  cases inner <;> cases outer <;> intro env hc t hF
  all_goals read_hyperbolic_angle_parts at hF ⊢
  case false.false => finish_hyperbolic_angle_parts (false, false)
  case false.true => finish_hyperbolic_angle_parts (false, true)
  case true.false => finish_hyperbolic_angle_parts (true, false)
  case true.true => finish_hyperbolic_angle_parts (true, true)

end RealHyperbolicAngleParts

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule053ArctanOfLinearInTanhReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.chart rubi05_03_07Rule053ArctanOfLinearInTanhReduction false false with id := "integration.rubi05_03_07Rule053ArctanOfLinearInTanhReductionRealDerivativeParts" }

def rubi05_03_07Rule053ArctanOfLinearInTanhReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule053ArctanOfLinearInTanhReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule053ArctanOfLinearInTanhReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule053ArctanOfLinearInTanhReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule053ArctanOfLinearInTanhReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.holds E rubi05_03_07Rule053ArctanOfLinearInTanhReduction false false rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule054ArccotOfLinearInTanhReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.chart rubi05_03_07Rule054ArccotOfLinearInTanhReduction false true with id := "integration.rubi05_03_07Rule054ArccotOfLinearInTanhReductionRealDerivativeParts" }

def rubi05_03_07Rule054ArccotOfLinearInTanhReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule054ArccotOfLinearInTanhReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule054ArccotOfLinearInTanhReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule054ArccotOfLinearInTanhReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule054ArccotOfLinearInTanhReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.holds E rubi05_03_07Rule054ArccotOfLinearInTanhReduction false true rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule055ArctanOfLinearInCothReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.chart rubi05_03_07Rule055ArctanOfLinearInCothReduction true false with id := "integration.rubi05_03_07Rule055ArctanOfLinearInCothReductionRealDerivativeParts" }

def rubi05_03_07Rule055ArctanOfLinearInCothReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule055ArctanOfLinearInCothReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule055ArctanOfLinearInCothReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule055ArctanOfLinearInCothReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule055ArctanOfLinearInCothReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.holds E rubi05_03_07Rule055ArctanOfLinearInCothReduction true false rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule056ArccotOfLinearInCothReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.chart rubi05_03_07Rule056ArccotOfLinearInCothReduction true true with id := "integration.rubi05_03_07Rule056ArccotOfLinearInCothReductionRealDerivativeParts" }

def rubi05_03_07Rule056ArccotOfLinearInCothReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule056ArccotOfLinearInCothReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule056ArccotOfLinearInCothReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule056ArccotOfLinearInCothReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule056ArccotOfLinearInCothReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.holds E rubi05_03_07Rule056ArccotOfLinearInCothReduction true true rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule057ArctanOfLinearInTanhReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.chart rubi05_03_07Rule057ArctanOfLinearInTanhReduction false false with id := "integration.rubi05_03_07Rule057ArctanOfLinearInTanhReductionRealDerivativeParts" }

def rubi05_03_07Rule057ArctanOfLinearInTanhReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule057ArctanOfLinearInTanhReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule057ArctanOfLinearInTanhReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule057ArctanOfLinearInTanhReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule057ArctanOfLinearInTanhReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.holds E rubi05_03_07Rule057ArctanOfLinearInTanhReduction false false rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule058ArccotOfLinearInTanhReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.chart rubi05_03_07Rule058ArccotOfLinearInTanhReduction false true with id := "integration.rubi05_03_07Rule058ArccotOfLinearInTanhReductionRealDerivativeParts" }

def rubi05_03_07Rule058ArccotOfLinearInTanhReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule058ArccotOfLinearInTanhReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule058ArccotOfLinearInTanhReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule058ArccotOfLinearInTanhReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule058ArccotOfLinearInTanhReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.holds E rubi05_03_07Rule058ArccotOfLinearInTanhReduction false true rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule059ArctanOfLinearInCothReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.chart rubi05_03_07Rule059ArctanOfLinearInCothReduction true false with id := "integration.rubi05_03_07Rule059ArctanOfLinearInCothReductionRealDerivativeParts" }

def rubi05_03_07Rule059ArctanOfLinearInCothReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule059ArctanOfLinearInCothReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule059ArctanOfLinearInCothReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule059ArctanOfLinearInCothReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule059ArctanOfLinearInCothReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.holds E rubi05_03_07Rule059ArctanOfLinearInCothReduction true false rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule060ArccotOfLinearInCothReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.chart rubi05_03_07Rule060ArccotOfLinearInCothReduction true true with id := "integration.rubi05_03_07Rule060ArccotOfLinearInCothReductionRealDerivativeParts" }

def rubi05_03_07Rule060ArccotOfLinearInCothReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule060ArccotOfLinearInCothReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule060ArccotOfLinearInCothReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule060ArccotOfLinearInCothReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule060ArccotOfLinearInCothReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.holds E rubi05_03_07Rule060ArccotOfLinearInCothReduction true true rfl rfl⟩

/-- At the phase 1, both hyperbolic ratios are positive and their slopes are nonzero. -/
private theorem hyperbolic_example :
    0 < Real.tanh 1 ∧ 0 < RealFunctions.coth 1 ∧
    (1 : ℝ) / Real.cosh 1 ^ 2 ≠ 0 ∧ (-1 : ℝ) / Real.sinh 1 ^ 2 ≠ 0 := by
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
  have hc := Real.cosh_pos (1 : ℝ)
  simp only [Real.tanh_eq_sinh_div_cosh, RealFunctions.coth, one_div_div]
  exact ⟨div_pos hs hc, div_pos hc hs, div_ne_zero one_ne_zero (pow_ne_zero _ hc.ne'),
    div_ne_zero (by norm_num) (pow_ne_zero _ hs.ne')⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.weightedChart rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction true false with id := "integration.rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts" }

def rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.weighted_holds E rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction true false rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.weightedChart rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction false false with id := "integration.rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReductionRealDerivativeParts" }

def rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.weighted_holds E rubi05_03_07Rule065LinearPowerTimesArctanOfLinearInTanhReduction false false rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.weightedChart rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction false true with id := "integration.rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReductionRealDerivativeParts" }

def rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.weighted_holds E rubi05_03_07Rule066LinearPowerTimesArccotOfLinearInTanhReduction false true rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.weightedChart rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction true false with id := "integration.rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts" }

def rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.weighted_holds E rubi05_03_07Rule067LinearPowerTimesArctanOfLinearInCothReduction true false rfl rfl⟩

/-- Integrate by parts using a real sum of squares for the derivative denominator. -/
def rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReductionRealDerivativeParts : CalculusRule :=
  { RealHyperbolicAngleParts.weightedChart rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction true true with id := "integration.rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReductionRealDerivativeParts" }

def rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReductionRealDerivativeParts.heads : List HeadSemantics := []

theorem rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReductionRealDerivativeParts_holds_real :
    rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReductionRealDerivativeParts.HoldsForAllExponentsWithHeads rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReductionRealDerivativeParts.heads .real :=
  ⟨by simp [rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReductionRealDerivativeParts.heads, AllHeadsHaveMeaning],
    fun E _ => RealHyperbolicAngleParts.weighted_holds E rubi05_03_07Rule068LinearPowerTimesArccotOfLinearInCothReduction true true rfl rfl⟩

end OSR.Rubi
