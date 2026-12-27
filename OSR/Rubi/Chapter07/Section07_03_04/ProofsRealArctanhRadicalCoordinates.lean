module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules023To092
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

/-! # Interior and exterior real radical coordinates for inverse hyperbolic tangents -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealArctanhRadicalCoordinates

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def div := Expr.app2 .div
def sq (v : Expr) := Expr.pow v (.int 2)
def root (v : Expr) := Expr.app2 .root v (.int 2)
def inv (v : Expr) := Expr.pow v (.int (-1))
def x := Expr.var "x"
def z := mul (.var "c") x
def param (outer : Bool) := if outer then inv z else z
def scale (outer : Bool) : Expr := if outer then .app1 .neg (.var "d") else .var "d"
def rad (outer : Bool) := if outer then sub (sq z) (.int 1) else sub (.int 1) (sq z)
def affine (u : Expr) := add (.var "a") (mul (.var "b") u)
def halfLog (u : Expr) := div (.app1 .ln (div (add (.int 1) u) (sub (.int 1) u))) (.int 2)
def denom (weighted : Bool) (v : Expr) := if weighted then mul x v else v
def quad := add (.var "d") (mul (.var "e") (sq x))
def relation := Condition.eq (add (mul (sq (.var "c")) (.var "d")) (.var "e")) (.int 0)
def chart (r : CalculusRule) (outer weighted : Bool) : CalculusRule :=
  { r with
    shape := .antiderivRec
    body := mul (affine (.app1 .arctanh (param outer))) (inv (denom weighted (root quad)))
    result := mul (inv (root (scale outer))) (.var "I1")
    integrals := [("I1", mul (affine (halfLog (param outer))) (inv (denom weighted (root (rad outer)))))]
    offCutComplex := []
    description := "Extract the real radical scale and use a positive logarithm ratio for the inverse angle"
    conditions := [relation] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem exterior {u : ℝ} (h₀ : u ≠ 0) (hl : -1 < u⁻¹) (hu : u⁻¹ < 1) : 0 < u^2-1 := by
  have h := abs_lt.mpr ⟨hl,hu⟩
  rw [abs_inv, inv_lt_one₀ (abs_pos.mpr h₀)] at h
  have hs := sq_abs u
  nlinarith

open Lean.Parser.Tactic in
macro "read_real_arctanh_radical" loc:(location)? : tactic =>
  `(tactic| simp [chart, relation, x, z, param, scale, rad, affine, halfLog, denom, quad, root, sq, inv,
    RealArctanhRadicalCoordinates.mul, RealArctanhRadicalCoordinates.add,
    RealArctanhRadicalCoordinates.sub, RealArctanhRadicalCoordinates.div,
    DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, assignmentWithIntegralValues, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one, negative_one,
    real_root_two, real_root_defined_two, -mul_inv_rev, -mul_eq_zero, -abs_mul] $[$loc]?)

set_option hygiene false in
macro "finish_real_arctanh_radical" "(" outer:term "," weighted:term ")" : tactic => `(tactic| (
  let U v := env "c"*v
  let A v := if $outer then (U v)⁻¹ else U v
  let R v := if $outer then (U v)^2-1 else 1-(U v)^2
  let Q v := env "d"+env "e"*v^2
  let K := if $outer then -env "d" else env "d"
  let W (v : ℝ) : ℝ := if $weighted then v else 1
  have hrel := hc relation (by simp)
  read_real_arctanh_radical at hrel
  have eqQ (v : ℝ) : Q v = K*R v := by
    dsimp [Q,K,R,U]
    linear_combination v^2*hrel
  have hLo : ∀ᶠ v in 𝓝 t, -1 < A v := by tauto
  have hHi : ∀ᶠ v in 𝓝 t, A v < 1 := by tauto
  have hU : $outer = true → ∀ᶠ v in 𝓝 t, U v ≠ 0 := by
    intro he
    first | contradiction | tauto
  have hR : ∀ᶠ v in 𝓝 t, 0 < R v := by
    first
    | exact (((hU rfl).and hLo).and hHi).mono fun _ hv => exterior hv.1.1 hv.1.2 hv.2
    | exact (hLo.and hHi).mono fun v hv => show 0 < 1-(U v)^2 by
        change -1 < U v ∧ U v < 1 at hv
        nlinarith [mul_pos (show 0 < 1-U v by linarith) (show 0 < 1+U v by linarith)]
  have hQ : ∀ᶠ v in 𝓝 t, 0 ≤ Q v := by tauto
  have hQ0 : ∀ᶠ v in 𝓝 t, W v * √(Q v) ≠ 0 := by
    first | simpa [W,Q] using hF.2.2 | simpa [W,Q] using hF.2.2.2 | exact hF.2.2
  have hK : 0 < K := by
    have h₀ := (mul_ne_zero_iff.1 hQ0.self_of_nhds).2
    have hh : 0 < Q t := lt_of_le_of_ne hQ.self_of_nhds (Ne.symm fun he => h₀ (by rw [he,Real.sqrt_zero]))
    rw [eqQ] at hh
    exact pos_of_mul_pos_left hh hR.self_of_nhds.le
  have hW := hQ0.mono fun _ hv => (mul_ne_zero_iff.1 hv).1
  have hRad : ∀ᶠ v in 𝓝 t, if $outer then 1 ≤ |U v| else |U v| ≤ 1 := by
    apply hR.mono
    intro v hv
    dsimp [R] at hv
    simp only [ite_true, ite_false, Bool.false_eq_true]
    nlinarith [sq_abs (U v), abs_nonneg (U v)]
  have hRoot := (hW.and hR).mono fun _ hv => mul_ne_zero hv.1 (Real.sqrt_pos.2 hv.2).ne'
  have hRat0 := hHi.mono fun v hv => show 1-A v ≠ 0 by linarith
  have hRat := (hLo.and hHi).mono fun v hv => show 0 < (1+A v)/(1-A v) by
    exact div_pos (by linarith [hv.1]) (by linarith [hv.2])
  refine ⟨?_, fun Φ hI => ⟨?_, ?_⟩⟩
  · first
    | have h : ∀ᶠ v in 𝓝 t, U v ≠ 0 := hU (by decide)
      dsimp [A,U,R,W] at hRat0 hRat hRad hRoot h
      try simp only [one_mul, ite_true, ite_false, Bool.false_eq_true] at hRat0 hRat hRad hRoot
      tauto
    | dsimp [A,U,R,W] at hRat0 hRat hRad hRoot
      try simp only [one_mul, ite_true, ite_false, Bool.false_eq_true] at hRat0 hRat hRad hRoot
      tauto
  · simpa [K] using And.intro hK.le (Real.sqrt_pos.2 hK).ne'
  · have hI' : HasDerivAt (Φ "I1") ((env "a"+env "b"*(Real.log ((1+A t)/(1-A t))/2))*(W t*√(R t))⁻¹) t := by
      simpa [A,U,R,W] using hI
    have h : HasDerivAt (fun v => (√K)⁻¹ * Φ "I1" v)
        ((env "a"+env "b"*Real.artanh (A t))*(W t*√(Q t))⁻¹) t := by
      refine (hI'.const_mul (√K)⁻¹).congr_deriv ?_
      rw [show Real.artanh (A t) = Real.log ((1+A t)/(1-A t))/2 by
        rw [Real.artanh_eq_half_log ⟨hLo.self_of_nhds.le,hHi.self_of_nhds.le⟩]; ring]
      rw [eqQ, Real.sqrt_mul hK.le]
      try simp only [mul_inv_rev]
      ring
    simpa [K,W,Q,A,U] using h
  ))

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (outer weighted : Bool) (hx : r.x = "x")
    (hvalid : weighted = true → outer = true) :
    (chart r outer weighted).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r outer weighted).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hx]
  cases outer <;> cases weighted <;> intro env hc t hF <;> read_real_arctanh_radical at hF ⊢
  case false.false => finish_real_arctanh_radical (false, false)
  case false.true => cases hvalid rfl
  case true.false => finish_real_arctanh_radical (true, false)
  case true.true => finish_real_arctanh_radical (true, true)

end RealArctanhRadicalCoordinates
/-- Use the real radical on the domain of the input angle. -/
def rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedFormRealRadical : CalculusRule :=
  { RealArctanhRadicalCoordinates.chart rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm false false with id := "integration.rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedFormRealRadical" }

def rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedFormRealRadical.heads : List HeadSemantics := []

theorem rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedFormRealRadical_holds_real :
    rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedFormRealRadical.HoldsForAllExponentsWithHeads rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedFormRealRadical.heads .real :=
  ⟨by simp [rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedFormRealRadical.heads, AllHeadsHaveMeaning],
    fun E _ => RealArctanhRadicalCoordinates.holds E rubi07_03_04Rule023LinearInArctanhOverSqrtQuadraticBinomialClosedForm false false rfl (by decide)⟩

/-- Use the real radical on the domain of the input angle. -/
def rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedFormRealRadical : CalculusRule :=
  { RealArctanhRadicalCoordinates.chart rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm true false with id := "integration.rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedFormRealRadical" }

def rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedFormRealRadical.heads : List HeadSemantics := []

theorem rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedFormRealRadical_holds_real :
    rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedFormRealRadical.HoldsForAllExponentsWithHeads rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedFormRealRadical.heads .real :=
  ⟨by simp [rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedFormRealRadical.heads, AllHeadsHaveMeaning],
    fun E _ => RealArctanhRadicalCoordinates.holds E rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm true false rfl (by decide)⟩

/-- Use the real radical on the domain of the input angle. -/
def rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadical : CalculusRule :=
  { RealArctanhRadicalCoordinates.chart rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm true true with id := "integration.rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadical" }

def rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadical.heads : List HeadSemantics := []

theorem rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadical_holds_real :
    rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadical.HoldsForAllExponentsWithHeads rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadical.heads .real :=
  ⟨by simp [rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedFormRealRadical.heads, AllHeadsHaveMeaning],
    fun E _ => RealArctanhRadicalCoordinates.holds E rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm true true rfl (by decide)⟩

end OSR.Rubi
