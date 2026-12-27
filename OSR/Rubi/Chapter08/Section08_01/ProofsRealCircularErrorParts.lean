module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules056To067OfSinCosSinhOrCoshTimesErfErfcAndErfi
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.ErrorIntegrals

@[expose] public section
noncomputable section

/-! # Real trigonometric products with error functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealCircularErrorParts

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def neg := Expr.app1 .neg
def sq (e : Expr) := e.pow (.int 2)
def inv (e : Expr) := e.pow (.int (-1))
def x := Expr.var "x"
def b := Expr.var "b"
def d := Expr.var "d"
def phase := add (.var "c") (mul d (sq x))
def error (s : OpenMathSymbol) : Expr := .head s (.args [mul b x])
def primitive (s : OpenMathSymbol) (growing complement : Bool) : Expr :=
  let w := sq (mul b x)
  let k := inv (mul (.app2 .root (.const .pi) (.int 2)) b)
  let q := mul k (.app1 .exp (if growing then w else neg w))
  add (mul x (error s)) (if growing == complement then q else neg q)

def chart (r : CalculusRule) (s : OpenMathSymbol) (cosine growing complement : Bool) : CalculusRule :=
  let V := primitive s growing complement
  let T := Expr.app1 (if cosine then .cos else .sin) phase
  let D := Expr.app1 (if cosine then .sin else .cos) phase
  { r with
    result := sub (mul T V) (mul (mul (.int (if cosine then -2 else 2)) d) (.var "I1"))
    integrals := [("I1", mul (mul x D) V)]
    offCutComplex := []
    description := "Integrate by parts using the real error-function primitive"
    conditions := [.ne b (.int 0)] }

private theorem primitive_deriv {G : ℝ → ℝ} {b t σ ε : ℝ} (hb : b ≠ 0) (hσ : σ ^ 2 = 1)
    (hG : HasDerivAt G (ε * 2 / √Real.pi * Real.exp (σ * (b*t)^2)) (b*t)) :
    HasDerivAt (fun v => v * G (b*v) - ε*σ*(√Real.pi*b)⁻¹ * Real.exp (σ*(b*v)^2)) (G (b*t)) t := by
  have hb' := ((hasDerivAt_id' t).const_mul b).congr_deriv (mul_one b)
  have hE := (((hb'.fun_pow 2).const_mul σ).exp).const_mul (ε*σ*(√Real.pi*b)⁻¹)
  refine (((hasDerivAt_id' t).fun_mul (hG.comp t hb')).fun_sub hE).congr_deriv ?_
  norm_num only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show ε * σ * (√Real.pi * b)⁻¹ * (Real.exp (σ * (b * t) ^ 2) * (σ * (2 * (b * t) * b))) =
      t * (ε * 2 / √Real.pi * Real.exp (σ * (b * t) ^ 2) * b) by
    have hp := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp
    rw [hσ]; ring]
  ring

private theorem parts {V T Φ : ℝ → ℝ} {t g k q : ℝ}
    (hV : HasDerivAt V g t) (hT : HasDerivAt T (k*q) t)
    (hΦ : HasDerivAt Φ (q*V t) t) :
    HasDerivAt (fun v => T v * V v - k * Φ v) (T t*g) t := by
  exact ((hT.fun_mul hV).fun_sub (hΦ.const_mul k)).congr_deriv (by ring)

open Lean.Parser.Tactic in
macro "read_real_error_parts" "(" hd:term "," hm:term ")" loc:(location)? : tactic =>
  `(tactic| simp [ chart, primitive, error, phase, x, b, d, mul, add, sub, neg, sq, inv,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, Function.update, ($hd), ($hm),
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one,
    Real.sqrt_ne_zero'.2 Real.pi_pos, -mul_inv_rev] $[$loc]?)

set_option hygiene false in
macro "finish_real_error_parts" "(" hG:ident "," sign:term "," eps:term ")" : tactic =>
  `(tactic| (
    have eh := ($hG).head
    have ed := ($hG).dom
    simp only [FieldInterpretation.withHeadInterpretation] at eh ed
    read_real_error_parts (eh, ed) at hc hF ⊢
    have hb : env "b" ≠ 0 := hc
    have hv := primitive_deriv (σ := $sign) (ε := $eps) hb (by norm_num)
      (by first | exact Heads.hasDerivAt_realErf (env "b"*t) | exact Heads.hasDerivAt_realErfc (env "b"*t) |
          exact Heads.hasDerivAt_realErfi (env "b"*t) |
          simpa [div_eq_mul_inv] using Heads.hasDerivAt_realErf (env "b"*t) |
          simpa [div_eq_mul_inv] using Heads.hasDerivAt_realErfc (env "b"*t) |
          simpa [div_eq_mul_inv] using Heads.hasDerivAt_realErfi (env "b"*t))
    have hp := (((hasDerivAt_id' t).fun_pow 2).const_mul (env "d")).const_add (env "c")
    refine ⟨by simp [hb, Real.pi_pos.le], fun Φ hI => ⟨?_, ?_⟩⟩
    · first | exact hb | exact fun _ => hb | simp [hb, Real.pi_pos.le]
    · simp only [one_mul, neg_one_mul, neg_mul, mul_neg, neg_neg, sub_eq_add_neg] at hv
      first
      | have ht : HasDerivAt (fun v => Real.sin (env "c" + env "d" * v^2))
            ((2*env "d")*(t*Real.cos (env "c"+env "d"*t^2))) t := hp.sin.congr_deriv (by norm_num; ring)
        exact parts hv ht (Φ := Φ "I1") hI
      | have ht : HasDerivAt (fun v => Real.cos (env "c" + env "d" * v^2))
            ((-2*env "d")*(t*Real.sin (env "c"+env "d"*t^2))) t := hp.cos.congr_deriv (by norm_num; ring)
        simpa only [sub_eq_add_neg, neg_mul, neg_neg] using parts hv ht (Φ := Φ "I1") hI
  ))

end RealCircularErrorParts
open RealCircularErrorParts

/-- Use a real integration-by-parts formula for the circular phase. -/
def rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionRealParts : CalculusRule :=
  { chart rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion ⟨"rubi1", "Erf"⟩ false false false with
    id := "integration.rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionRealParts" }

def rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionRealParts.heads : List HeadSemantics := [Heads.erf]

theorem rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionRealParts_holds_real :
    rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionRealParts.HoldsForAllExponentsWithHeads rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionRealParts.heads .real := by
  refine ⟨by simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionRealParts.heads, AllHeadsHaveMeaning, Heads.erf], ?_⟩
  intro E hE
  have law := ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansionRealParts, chart, rubi08_01Rule056SinOfQuadraticBinomialTimesErfExpansion]
  intro env hc t hF
  finish_real_error_parts (law, (-1), 1)

/-- Use a real integration-by-parts formula for the circular phase. -/
def rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionRealParts : CalculusRule :=
  { chart rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion ⟨"rubi1", "Erfc"⟩ false false true with
    id := "integration.rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionRealParts" }

def rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionRealParts.heads : List HeadSemantics := [Heads.erfc]

theorem rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionRealParts_holds_real :
    rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionRealParts.HoldsForAllExponentsWithHeads rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionRealParts.heads .real := by
  refine ⟨by simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionRealParts.heads, AllHeadsHaveMeaning, Heads.erfc], ?_⟩
  intro E hE
  have law := ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansionRealParts, chart, rubi08_01Rule057SinOfQuadraticBinomialTimesErfcExpansion]
  intro env hc t hF
  finish_real_error_parts (law, (-1), (-1))

/-- Use a real integration-by-parts formula for the circular phase. -/
def rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionRealParts : CalculusRule :=
  { chart rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion ⟨"rubi1", "Erfi"⟩ false true false with
    id := "integration.rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionRealParts" }

def rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionRealParts.heads : List HeadSemantics := [Heads.erfi]

theorem rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionRealParts_holds_real :
    rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionRealParts.HoldsForAllExponentsWithHeads rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionRealParts.heads .real := by
  refine ⟨by simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionRealParts.heads, AllHeadsHaveMeaning, Heads.erfi], ?_⟩
  intro E hE
  have law := ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansionRealParts, chart, rubi08_01Rule058SinOfQuadraticBinomialTimesErfiExpansion]
  intro env hc t hF
  finish_real_error_parts (law, 1, 1)

/-- Use a real integration-by-parts formula for the circular phase. -/
def rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionRealParts : CalculusRule :=
  { chart rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion ⟨"rubi1", "Erf"⟩ true false false with
    id := "integration.rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionRealParts" }

def rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionRealParts.heads : List HeadSemantics := [Heads.erf]

theorem rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionRealParts_holds_real :
    rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionRealParts.HoldsForAllExponentsWithHeads rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionRealParts.heads .real := by
  refine ⟨by simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionRealParts.heads, AllHeadsHaveMeaning, Heads.erf], ?_⟩
  intro E hE
  have law := ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansionRealParts, chart, rubi08_01Rule059CosOfQuadraticBinomialTimesErfExpansion]
  intro env hc t hF
  finish_real_error_parts (law, (-1), 1)

/-- Use a real integration-by-parts formula for the circular phase. -/
def rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionRealParts : CalculusRule :=
  { chart rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion ⟨"rubi1", "Erfc"⟩ true false true with
    id := "integration.rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionRealParts" }

def rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionRealParts.heads : List HeadSemantics := [Heads.erfc]

theorem rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionRealParts_holds_real :
    rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionRealParts.HoldsForAllExponentsWithHeads rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionRealParts.heads .real := by
  refine ⟨by simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionRealParts.heads, AllHeadsHaveMeaning, Heads.erfc], ?_⟩
  intro E hE
  have law := ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansionRealParts, chart, rubi08_01Rule060CosOfQuadraticBinomialTimesErfcExpansion]
  intro env hc t hF
  finish_real_error_parts (law, (-1), (-1))

/-- Use a real integration-by-parts formula for the circular phase. -/
def rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionRealParts : CalculusRule :=
  { chart rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion ⟨"rubi1", "Erfi"⟩ true true false with
    id := "integration.rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionRealParts" }

def rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionRealParts.heads : List HeadSemantics := [Heads.erfi]

theorem rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionRealParts_holds_real :
    rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionRealParts.HoldsForAllExponentsWithHeads rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionRealParts.heads .real := by
  refine ⟨by simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionRealParts.heads, AllHeadsHaveMeaning, Heads.erfi], ?_⟩
  intro E hE
  have law := ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionRealParts.heads]) hE
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansionRealParts, chart, rubi08_01Rule061CosOfQuadraticBinomialTimesErfiExpansion]
  intro env hc t hF
  finish_real_error_parts (law, 1, 1)

end OSR.Rubi
