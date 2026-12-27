module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_02.StatedRules019To034OfExpSinOrCosTimesPowersOfFresnelSAndFresnelC
public import OSR.Rubi.Chapter08.Section08_02.StatedRules029To030
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Real quadratic phases times Fresnel integrals -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealQuadraticFresnelParts

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def sq (e : Expr) := e.pow (.int 2)
def inv (e : Expr) := e.pow (.int (-1))
def x := Expr.var "x"
def b := Expr.var "b"
def d := Expr.var "d"
def phase (exponential : Bool) :=
  let w := mul d (sq x)
  if exponential then add (.var "c") w else w

def fresnel (sine : Bool) : Expr :=
  .head ⟨"rubi1", if sine then "FresnelS" else "FresnelC"⟩ (.args [mul b x])

def primitive (sine : Bool) : Expr :=
  let w := mul (mul (.const .pi) (inv (.int 2))) (sq (mul b x))
  let q := mul (inv (mul (.const .pi) b)) (.app1 (if sine then .cos else .sin) w)
  add (mul x (fresnel sine)) (if sine then q else .app1 .neg q)

def chart (r : CalculusRule) (sine exponential : Bool) : CalculusRule :=
  let V := primitive sine
  let T := Expr.app1 (if exponential then .exp else if sine then .cos else .sin) (phase exponential)
  let D := Expr.app1 (if exponential then .exp else if sine then .sin else .cos) (phase exponential)
  { r with
    shape := .antiderivRec
    result := sub (mul T V) (mul (mul (.int (if exponential || !sine then 2 else -2)) d) (.var "I1"))
    integrals := [("I1", mul (mul x D) V)]
    offCutComplex := []
    description := "Integrate by parts using the real primitive of the scaled Fresnel integral"
    conditions := [.ne b (.int 0)] }

private theorem primitive_deriv (sine : Bool) {b t : ℝ} (hb : b ≠ 0) :
    let G := if sine then Heads.realFresnelS else Heads.realFresnelC
    let C := if sine then Real.cos else fun w => -Real.sin w
    HasDerivAt (fun v => v*G (b*v) + (Real.pi*b)⁻¹*C (Real.pi*2⁻¹*(b*v)^2)) (G (b*t)) t := by
  let w v := Real.pi * 2⁻¹ * (b*v)^2
  have hb' := ((hasDerivAt_id' t).const_mul b).congr_deriv (mul_one b)
  have hw : HasDerivAt w (Real.pi*b*b*t) t :=
    ((hb'.fun_pow 2).const_mul (Real.pi*2⁻¹)).congr_deriv (by norm_num; ring)
  have hw' : w t = Real.pi * (b*t)^2 / 2 := by dsimp [w]; ring
  have hk : (Real.pi*b)⁻¹ * (Real.pi*b*b*t) = b*t := by
    field_simp [Real.pi_ne_zero, hb]
  cases sine
  · have hG := (Heads.hasDerivAt_realFresnelC (b*t)).comp t hb'
    refine (((hasDerivAt_id' t).fun_mul hG).fun_add ((hw.sin.neg).const_mul ((Real.pi*b)⁻¹))).congr_deriv ?_
    simp only [hw', Function.comp_apply, Bool.false_eq_true, ite_true, ite_false]
    linear_combination -(Real.cos (Real.pi * (b*t)^2 / 2)) * hk
  · have hG := (Heads.hasDerivAt_realFresnelS (b*t)).comp t hb'
    refine (((hasDerivAt_id' t).fun_mul hG).fun_add (hw.cos.const_mul ((Real.pi*b)⁻¹))).congr_deriv ?_
    simp only [hw', Function.comp_apply, Bool.false_eq_true, ite_true, ite_false]
    linear_combination -(Real.sin (Real.pi * (b*t)^2 / 2)) * hk

private theorem parts {V T Φ : ℝ → ℝ} {t g k q : ℝ}
    (hV : HasDerivAt V g t) (hT : HasDerivAt T (k*q) t)
    (hΦ : HasDerivAt Φ (q*V t) t) :
    HasDerivAt (fun v => T v * V v - k * Φ v) (T t*g) t := by
  exact ((hT.fun_mul hV).fun_sub (hΦ.const_mul k)).congr_deriv (by ring)

set_option hygiene false in
macro "finish_real_fresnel_parts" "(" sine:term "," exponential:term ")" : tactic =>
  `(tactic| (
    have eh := law.head
    have ed := law.dom
    simp only [FieldInterpretation.withHeadInterpretation] at eh ed
    simp [chart, primitive, fresnel, phase, x, b, d, RealQuadraticFresnelParts.mul, add, sub, RealQuadraticFresnelParts.sq, inv,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      ConditionHoldsWithPowers, assignmentWithIntegralValues, Function.update, eh, ed,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real,
      realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one,
      Real.pi_ne_zero, -mul_inv_rev] at hc hF ⊢
    have hb : env "b" ≠ 0 := hc
    have hv := primitive_deriv $sine hb (t := t)
    simp only [Bool.false_eq_true, ite_false, ite_true, mul_neg] at hv
    let c := if $exponential then env "c" else 0
    let w v := c+env "d"*v^2
    have hp : HasDerivAt w (2*env "d"*t) t :=
      (((hasDerivAt_id' t).fun_pow 2).const_mul (env "d")).const_add c |>.congr_deriv (by norm_num; ring)
    refine ⟨by simp [hb], fun Φ hI => ⟨by simp [hb], ?_⟩⟩
    first
    | have ht : HasDerivAt (fun v => Real.exp (w v)) ((2*env "d")*(t*Real.exp (w t))) t := hp.exp.congr_deriv (by ring)
      simpa [w,c] using parts hv ht (Φ := Φ "I1") hI
    | have ht : HasDerivAt (fun v => Real.sin (w v)) ((2*env "d")*(t*Real.cos (w t))) t := hp.sin.congr_deriv (by ring)
      simpa [w,c] using parts hv ht (Φ := Φ "I1") (by simpa [w,c] using hI)
    | have ht : HasDerivAt (fun v => Real.cos (w v)) ((-2*env "d")*(t*Real.sin (w t))) t := hp.cos.congr_deriv (by ring)
      simpa [w,c,sub_eq_add_neg,neg_mul] using parts hv ht (Φ := Φ "I1") (by simpa [w,c] using hI)
  ))

end RealQuadraticFresnelParts
open RealQuadraticFresnelParts

/-- Use the real Fresnel primitive in the by-parts remainder. -/
def rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansionRealParts : CalculusRule :=
  { RealQuadraticFresnelParts.chart rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion true true with
    id := "integration.rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansionRealParts" }

def rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansionRealParts.heads : List HeadSemantics := [Heads.fresnelS]

theorem rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansionRealParts_holds_real :
    rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansionRealParts.HoldsForAllExponentsWithHeads rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansionRealParts.heads .real := by
  refine ⟨by simp [rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansionRealParts.heads, AllHeadsHaveMeaning, Heads.fresnelS], ?_⟩
  intro E hE
  have law := FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansionRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansionRealParts, RealQuadraticFresnelParts.chart, rubi08_02Rule019ExpOfQuadraticBinomialTimesFresnelSExpansion]
  intro env hc t hF
  finish_real_fresnel_parts (true, true)

/-- Use the real Fresnel primitive in the by-parts remainder. -/
def rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansionRealParts : CalculusRule :=
  { RealQuadraticFresnelParts.chart rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion false true with
    id := "integration.rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansionRealParts" }

def rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansionRealParts.heads : List HeadSemantics := [Heads.fresnelC]

theorem rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansionRealParts_holds_real :
    rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansionRealParts.HoldsForAllExponentsWithHeads rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansionRealParts.heads .real := by
  refine ⟨by simp [rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansionRealParts.heads, AllHeadsHaveMeaning, Heads.fresnelC], ?_⟩
  intro E hE
  have law := FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansionRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansionRealParts, RealQuadraticFresnelParts.chart, rubi08_02Rule020ExpOfQuadraticBinomialTimesFresnelCExpansion]
  intro env hc t hF
  finish_real_fresnel_parts (false, true)

/-- Use the real Fresnel primitive in the by-parts remainder. -/
def rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedFormRealParts : CalculusRule :=
  { RealQuadraticFresnelParts.chart rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedForm true false with
    id := "integration.rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedFormRealParts" }

def rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedFormRealParts.heads : List HeadSemantics := [Heads.fresnelS]

theorem rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedFormRealParts_holds_real :
    rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedFormRealParts.HoldsForAllExponentsWithHeads rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedFormRealParts.heads .real := by
  refine ⟨by simp [rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedFormRealParts.heads, AllHeadsHaveMeaning, Heads.fresnelS], ?_⟩
  intro E hE
  have law := FresnelSHeadHasItsMeaning.real (by simp [rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedFormRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedFormRealParts, RealQuadraticFresnelParts.chart, rubi08_02Rule029CosOfXSquaredTimesFresnelSClosedForm]
  intro env hc t hF
  finish_real_fresnel_parts (true, false)

/-- Use the real Fresnel primitive in the by-parts remainder. -/
def rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedFormRealParts : CalculusRule :=
  { RealQuadraticFresnelParts.chart rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedForm false false with
    id := "integration.rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedFormRealParts" }

def rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedFormRealParts.heads : List HeadSemantics := [Heads.fresnelC]

theorem rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedFormRealParts_holds_real :
    rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedFormRealParts.HoldsForAllExponentsWithHeads rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedFormRealParts.heads .real := by
  refine ⟨by simp [rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedFormRealParts.heads, AllHeadsHaveMeaning, Heads.fresnelC], ?_⟩
  intro E hE
  have law := FresnelCHeadHasItsMeaning.real (by simp [rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedFormRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedFormRealParts, RealQuadraticFresnelParts.chart, rubi08_02Rule030SinOfXSquaredTimesFresnelCClosedForm]
  intro env hc t hF
  finish_real_fresnel_parts (false, false)

end OSR.Rubi
