module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real double-angle recurrences with affine weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealAffineAngleSplit

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def neg := Expr.app1 .neg
def inv (v : Expr) := Expr.pow v (.int (-1))
def sq (v : Expr) := Expr.pow v (.int 2)
def term (u v w : Expr) := mul (mul u v) w
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def d := Expr.var "d"
def f := Expr.var "f"
def m := Expr.var "m"
def angle := add (.var "e") (mul f (.var "x"))
def tangent := Expr.app1 .tan angle
def base := add a (mul b tangent)
def affine := add c (mul d (.var "x"))
def shift (k : ℤ) := if k = 0 then m else add m (.int k)
def power (k : ℤ) := Expr.pow affine (shift k)
def quotient (k : ℤ) := mul (power k) (inv base)
def delta := add (sq a) (sq b)

def quad := add (.int 1) (sq tangent)
def cosTwo := Expr.app1 .cos (mul (.int 2) angle)
def sinTwo := Expr.app1 .sin (mul (.int 2) angle)
def expandPositive := add (mul b cosTwo) (mul a sinTwo)
def expandNegative := add (mul a cosTwo) (neg (mul b sinTwo))

inductive Family where
  | logarithm | power | inverseSquare

def fromParts (r : CalculusRule) (guards : List Expr) (body denom direct scale correction : Expr)
    (terms : Expr × Expr) : CalculusRule :=
  { r with
    shape := .antiderivRec
    x := "x"
    body := body
    result := mul (inv denom) (add (add direct (mul scale (.var "I1"))) (mul correction (.var "I2")))
    conditions := guards.map (fun v => .ne v (.int 0))
    integrals := [("I1", terms.1), ("I2", terms.2)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real double-angle recurrence retaining the missing quadratic remainder" }

def chart (r : CalculusRule) : Family → CalculusRule
  | .logarithm =>
      let half := inv (.int 2)
      fromParts r [a, b, d] (term a b d) (term b half (.app1 .ln (.app1 .abs affine)))
        (mul d half) (neg (mul d delta)) (mul (inv affine) expandPositive, term (inv affine) tangent (inv (mul quad base)))
        (body := mul (inv affine) (inv base))
  | .power =>
      let k := mul d (shift 1)
      let half := inv (.int 2)
      fromParts r [a, b, d, shift 1] (term a b k) (term b half (power 1))
        (mul k half) (neg (mul k delta)) (mul (power 0) expandPositive, term (power 0) tangent (inv (mul quad base)))
        (body := quotient 0)
  | .inverseSquare =>
      let residual := add (mul a (add (sq tangent) (.int (-1)))) (term (.int 2) b (mul tangent (sq tangent)))
      fromParts r [a, b, d] (term a b d) (mul (neg (mul a b)) (mul (inv affine) (inv base))) f (mul f delta)
        (mul (inv affine) expandNegative, term (inv affine) residual (inv (mul quad (sq base))))
        (body := mul (inv (sq affine)) (inv base))

end RealAffineAngleSplit

open RealAffineAngleSplit

open Lean.Parser.Tactic in
local macro "read_angle_split" loc:(location)? : tactic =>
  `(tactic| simp [chart, fromParts, power, shift, tangent, angle, base, affine, quotient, RealAffineAngleSplit.delta, term,
    quad, cosTwo, sinTwo, expandPositive, expandNegative, RealAffineAngleSplit.add, RealAffineAngleSplit.mul,
    RealAffineAngleSplit.neg, RealAffineAngleSplit.inv, RealAffineAngleSplit.sq, RealAffineAngleSplit.a,
    RealAffineAngleSplit.b, RealAffineAngleSplit.c, RealAffineAngleSplit.d, RealAffineAngleSplit.f,
    RealAffineAngleSplit.m, ConditionHoldsWithPowers, assignmentWithIntegralValues, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, IsDifferentiableTerm, exprValue, assignmentWithIntegrals, evalWithPowers,
    DefinedWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] $[$loc]?)

private theorem double_angle_in_tan {z : ℝ} (h : Real.cos z ≠ 0) :
    Real.cos (2 * z) = (1 - Real.tan z ^ 2) * (1 + Real.tan z ^ 2)⁻¹ ∧
    Real.sin (2 * z) = (2 * Real.tan z) * (1 + Real.tan z ^ 2)⁻¹ := by
  have hq : 1 + Real.tan z ^ 2 ≠ 0 := by positivity
  rw [Real.cos_two_mul, Real.sin_two_mul]
  constructor <;> field_simp [hq] <;> rw [Real.tan_eq_sin_div_cos] <;> field_simp [h]
  · nlinarith [Real.sin_sq_add_cos_sq z]
  · simp only [add_comm (Real.cos z ^ 2) (Real.sin z ^ 2), Real.sin_sq_add_cos_sq, mul_one]

private theorem inverse_near {u : ℝ → ℝ} {x : ℝ}
    (h : ∀ᶠ y in 𝓝 x, u y ≠ 0 ∨ RealPowerIsDefined (u y) (-1)) :
    ∀ᶠ y in 𝓝 x, u y ≠ 0 := h.mono fun _ hv => hv.elim id RealPowerIsDefined.ne_zero

private theorem log_affine_deriv {c d x : ℝ} (h : c + d * x ≠ 0) :
    HasDerivAt (fun y => Real.log (c + d * y)) (d * (c + d * x)⁻¹) x := by
  have hW := ((hasDerivAt_id x).const_mul d).const_add c
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_log h).comp x hW

private theorem inverse_product_deriv {a b c d e f x : ℝ}
    (hc : Real.cos (e + f * x) ≠ 0) (hu : a + b * Real.tan (e + f * x) ≠ 0) (hw : c + d * x ≠ 0) :
    let T := Real.tan (e + f * x)
    let u := a + b * T
    let w := c + d * x
    HasDerivAt (fun y => (c + d * y)⁻¹ * (a + b * Real.tan (e + f * y))⁻¹)
      (-d * w⁻¹ ^ 2 * u⁻¹ - w⁻¹ * b * f * (1 + T ^ 2) * u⁻¹ ^ 2) x := by
  dsimp only
  have hT := hasDerivAt_real_fieldInterpretation_tan_linear e f x hc
  have hU := (hT.const_mul b).const_add a
  have hW := ((hasDerivAt_id x).const_mul d).const_add c
  refine ((hW.inv hw).fun_mul (hU.inv hu)).congr_deriv ?_
  simp only [FieldInterpretation.real, div_eq_mul_inv, ← inv_pow, Pi.inv_apply, id_eq]
  ring

private theorem affine_deriv {c d m x : ℝ} (h : RealPowerIsDefined (c + d * x) m) :
    HasDerivAt (fun y => (c + d * y) ^ m) ((c + d * x) ^ m * m * d * (c + d * x)⁻¹) x := by
  have hW := ((hasDerivAt_id x).const_mul d).const_add c
  have hP := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun y => c + d * y) h hW
  refine hP.congr_deriv ?_
  simp only [PowerExtension.real, FieldInterpretation.real, div_eq_mul_inv]
  ring

private theorem defined_shift {u p : ℝ} (h : RealPowerIsDefined u p) (k : ℤ) :
    RealPowerIsDefined u (p + k) := PowerDerivativeLaws.real.defined_add_int k h

private theorem power_shift {u p : ℝ} (h : u ≠ 0) (k : ℤ) :
    u ^ (p + (k : ℝ)) = u ^ p * u ^ k := PowerDerivativeLaws.real.pow_add_int u p k h

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (kind : Family) :
    (chart r kind).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r kind).body := by
  cases kind <;> (intro env hc x hF; read_angle_split at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
    have hcos := hF.2.1
    have hInv := hF.2.2
    have hu := inverse_near hInv
    have hu0 := hu.self_of_nhds
    have hq : ∀ y : ℝ, 1 + Real.tan (e + f * y) ^ 2 ≠ 0 := fun _ => by positivity
    have hDA := double_angle_in_tan hcos.self_of_nhds
  case' logarithm =>
    have hw := inverse_near hF.1
    have hp := log_affine_deriv hw.self_of_nhds
  case' power =>
    have hw := hF.1
    have hwUp := hw.mono fun _ h => by simpa using defined_shift h 1
    have hp := affine_deriv hwUp.self_of_nhds
  case' inverseSquare =>
    have hw := hF.1.mono fun _ h => h.elim id (fun hs hz => hs.ne_zero (by simp [hz]))
    have hp := inverse_product_deriv hcos.self_of_nhds hu0 hw.self_of_nhds
  all_goals
    refine ⟨?_, fun Φ h1 h2 => ⟨?_, ?_⟩⟩
    · have hW := hF.1
      first
      | simp [hW, hcos]
        exact hu.mono fun y h => Or.inl ⟨hq y, h⟩
      | simp [hW, hcos]
        constructor
        · exact hw.mono fun _ h => Or.inl h
        · exact hu.mono fun y h => Or.inl ⟨hq y, h⟩
    · first
      | obtain ⟨ha, hb, hd, hk⟩ := hc
        simp [ha, hb, hd, hk, hwUp]
      | obtain ⟨ha, hb, hd⟩ := hc
        simp [ha, hb, hd, hcos, hInv]
        first | exact hw | exact hw.mono fun _ h => Or.inl h
    simp only [← neg_mul]
    refine ((((hp.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).const_mul _).congr_deriv ?_
    rw [hDA.1, hDA.2]
    have hq0 := hq x
  case power.refine_3 =>
    obtain ⟨ha, hb, hd, hk⟩ := hc
    have hw0 := hw.self_of_nhds.ne_zero
    have hp' := power_shift (p := m) hw0 1
    simp only [Int.cast_one, zpow_one] at hp'
    simp only [hp']
    generalize Real.tan (e + f * x) = t at hu0 hq0 ⊢
    generalize (c + d * x) ^ m = w
    generalize c + d * x = affineAt at hw0 ⊢
    generalize hBase : a + b * t = baseAt at hu0 ⊢
    generalize hNext : m + 1 = nextAt at hk ⊢
    field_simp [ha, hb, hd, hk, hq0, hu0, hw0]
    simp only [← hBase, ← hNext]
    ring
  case logarithm.refine_3 | inverseSquare.refine_3 =>
    obtain ⟨ha, hb, hd⟩ := hc
    have hw0 := hw.self_of_nhds
    generalize Real.tan (e + f * x) = t at hu0 hq0 ⊢
    generalize c + d * x = affineAt at hw0 ⊢
    generalize hBase : a + b * t = baseAt at hu0 ⊢
    field_simp [ha, hb, hd, hq0, hu0, hw0]
    simp only [← hBase]
    ring

/-- Use real double angles and retain the remainder proportional to `a² + b²`. -/
def rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionRealAngleSplit : CalculusRule :=
  { chart rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction .inverseSquare with
    id := "integration.rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionRealAngleSplit" }

def rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionRealAngleSplit.heads : List HeadSemantics := []

theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionRealAngleSplit_holds_real :
    rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionRealAngleSplit.HoldsForAllExponentsWithHeads rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionRealAngleSplit.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionRealAngleSplit.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction .inverseSquare

private theorem angle_split_instance_9 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionRealAngleSplit
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionRealAngleSplit]
  read_angle_split

/-- Use real double angles and retain the remainder proportional to `a² + b²`. -/
def rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionRealAngleSplit : CalculusRule :=
  { chart rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction .logarithm with
    id := "integration.rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionRealAngleSplit" }

def rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionRealAngleSplit.heads : List HeadSemantics := []

theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionRealAngleSplit_holds_real :
    rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionRealAngleSplit.HoldsForAllExponentsWithHeads rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionRealAngleSplit.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionRealAngleSplit.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction .logarithm

private theorem angle_split_instance_12 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionRealAngleSplit
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReductionRealAngleSplit]
  read_angle_split

/-- Use real double angles and retain the remainder proportional to `a² + b²`. -/
def rubi04_03_10Rule013LinearPowerOverLinearInTanReductionRealAngleSplit : CalculusRule :=
  { chart rubi04_03_10Rule013LinearPowerOverLinearInTanReduction .power with
    id := "integration.rubi04_03_10Rule013LinearPowerOverLinearInTanReductionRealAngleSplit" }

def rubi04_03_10Rule013LinearPowerOverLinearInTanReductionRealAngleSplit.heads : List HeadSemantics := []

theorem rubi04_03_10Rule013LinearPowerOverLinearInTanReductionRealAngleSplit_holds_real :
    rubi04_03_10Rule013LinearPowerOverLinearInTanReductionRealAngleSplit.HoldsForAllExponentsWithHeads rubi04_03_10Rule013LinearPowerOverLinearInTanReductionRealAngleSplit.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule013LinearPowerOverLinearInTanReductionRealAngleSplit.heads], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_10Rule013LinearPowerOverLinearInTanReduction .power

private theorem angle_split_instance_13 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_10Rule013LinearPowerOverLinearInTanReductionRealAngleSplit
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "m" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_10Rule013LinearPowerOverLinearInTanReductionRealAngleSplit]
  read_angle_split
  norm_num [RealPowerIsDefined]

end OSR.Rubi
