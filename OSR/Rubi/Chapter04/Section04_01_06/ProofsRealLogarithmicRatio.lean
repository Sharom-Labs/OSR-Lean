module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules021To023
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Separate the logarithmic derivative from a real affine trigonometric ratio -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealLogarithmicTrigRatio

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def sq (v : Expr) := Expr.pow v (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def e := Expr.var "e"
def z := add (.var "d") (mul e (.var "x"))
def denominator := add (add a (mul b (.app1 .cos z))) (mul c (.app1 .sin z))
def amp := add (sq b) (sq c)
def coeffB (includeCos : Bool) := if includeCos then Expr.var "B" else .int 0
def coeffC (includeSin : Bool) := if includeSin then Expr.var "C" else .int 0
def q (includeCos includeSin : Bool) := div (add (mul b (coeffB includeCos)) (mul c (coeffC includeSin))) amp
def r (includeCos includeSin : Bool) := div (sub (mul c (coeffB includeCos)) (mul b (coeffC includeSin))) (mul e amp)
def numerator (includeCos includeSin : Bool) := add (add (.var "A") (mul (coeffB includeCos) (.app1 .cos z)))
  (mul (coeffC includeSin) (.app1 .sin z))

def chart (rule : CalculusRule) (includeCos includeSin : Bool) : CalculusRule :=
  let Q := q includeCos includeSin
  let R := r includeCos includeSin
  { rule with
    shape := .antiderivRec
    x := "x"
    body := div (numerator includeCos includeSin) denominator
    result := add (add (mul Q (.var "x")) (mul R (.app1 .ln (.app1 .abs denominator))))
      (mul (sub (.var "A") (mul a Q)) (.var "I1"))
    integrals := [("I1", div (.int 1) denominator)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Separate the real logarithmic derivative and reduce to the reciprocal of the denominator"
    conditions := [.ne e (.int 0), .ne amp (.int 0)] }

private theorem ratio_derivative {a b c d e A B C x : ℝ} (he : e ≠ 0) (hΔ : b^2+c^2 ≠ 0)
    (hD : a + b * Real.cos (d + e*x) + c * Real.sin (d + e*x) ≠ 0) {Φ : ℝ → ℝ}
    (hΦ : HasDerivAt Φ ((a + b * Real.cos (d + e*x) + c * Real.sin (d + e*x))⁻¹) x) :
    let D := fun v => a + b * Real.cos (d + e*v) + c * Real.sin (d + e*v)
    let Q := (b*B+c*C)/(b^2+c^2)
    let R := (c*B-b*C)/(e*(b^2+c^2))
    HasDerivAt (fun v => Q*v + R*Real.log (D v) + (A-a*Q)*Φ v)
      ((A + B * Real.cos (d + e*x) + C * Real.sin (d + e*x)) / D x) x := by
  intro D Q R
  have hz := ((hasDerivAt_id' x).const_mul e).const_add d
  have hd := ((hz.cos.const_mul b).const_add a).fun_add (hz.sin.const_mul c)
  refine (((((hasDerivAt_id' x).const_mul Q).fun_add ((hd.log hD).const_mul R))).fun_add
    (hΦ.const_mul (A-a*Q))).congr_deriv ?_
  dsimp [D, Q, R]
  field_simp [he, hΔ, hD]
  ring

open Lean.Parser.Tactic in
macro "read_log_ratio" loc:(location)? : tactic =>
  `(tactic| simp [chart, q, r, coeffB, coeffC, numerator, denominator, amp, z,
    RealLogarithmicTrigRatio.add, RealLogarithmicTrigRatio.sub, RealLogarithmicTrigRatio.mul,
    RealLogarithmicTrigRatio.div, RealLogarithmicTrigRatio.sq, RealLogarithmicTrigRatio.a, RealLogarithmicTrigRatio.b,
    RealLogarithmicTrigRatio.c, RealLogarithmicTrigRatio.e, ConditionHoldsWithPowers, assignmentWithIntegralValues,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, intValue_real_two, Real.log_abs] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (rule : CalculusRule) (includeCos includeSin : Bool) :
    (chart rule includeCos includeSin).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart rule includeCos includeSin).body := by
  cases includeCos <;> cases includeSin <;> (intro env hc x hF; read_log_ratio at hc hF ⊢)
  all_goals
    obtain ⟨he, hΔ⟩ := hc
    refine ⟨hF, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simpa [he, hΔ] using hF
    · first
      | exact ratio_derivative he hΔ hF.self_of_nhds hΦ
      | simpa using ratio_derivative (A := env "A") (B := 0) (C := env "C") he hΔ hF.self_of_nhds hΦ
      | simpa using ratio_derivative (A := env "A") (B := env "B") (C := 0) he hΔ hF.self_of_nhds hΦ
      | simpa using ratio_derivative (A := env "A") (B := 0) (C := 0) he hΔ hF.self_of_nhds hΦ

end RealLogarithmicTrigRatio

/-- Reduce to one reciprocal integral and a real logarithm. -/
def rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction : CalculusRule :=
  { RealLogarithmicTrigRatio.chart rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedForm true true with
    id := "integration.rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction" }

def rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction.heads : List HeadSemantics := []

theorem rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction_holds_real :
    rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction.HoldsForAllExponentsWithHeads rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction.heads .real :=
  ⟨by simp [rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigRatio.holds E rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedForm true true⟩

/-- With `a=B=2, C=3, d=x=0` and other coefficients one, the real ratio is nonconstant. -/
private theorem log_ratio_instance_21 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction
    let env : String → ℝ := fun v => if v = "d" ∨ v = "x" then 0 else if v = "a" ∨ v = "B" then 2 else if v = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction]
  read_log_ratio
  norm_num

/-- Reduce to one reciprocal integral and a real logarithm. -/
def rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction : CalculusRule :=
  { RealLogarithmicTrigRatio.chart rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedForm false true with
    id := "integration.rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction" }

def rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction.heads : List HeadSemantics := []

theorem rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction_holds_real :
    rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction.HoldsForAllExponentsWithHeads rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction.heads .real :=
  ⟨by simp [rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigRatio.holds E rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedForm false true⟩

/-- With `a=B=2, C=3, d=x=0` and other coefficients one, the real ratio is nonconstant. -/
private theorem log_ratio_instance_22 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction
    let env : String → ℝ := fun v => if v = "d" ∨ v = "x" then 0 else if v = "a" ∨ v = "B" then 2 else if v = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormRealLogarithmicReduction]
  read_log_ratio
  norm_num

/-- Reduce to one reciprocal integral and a real logarithm. -/
def rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormRealLogarithmicReduction : CalculusRule :=
  { RealLogarithmicTrigRatio.chart rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedForm true false with
    id := "integration.rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormRealLogarithmicReduction" }

def rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormRealLogarithmicReduction.heads : List HeadSemantics := []

theorem rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormRealLogarithmicReduction_holds_real :
    rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormRealLogarithmicReduction.HoldsForAllExponentsWithHeads rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormRealLogarithmicReduction.heads .real :=
  ⟨by simp [rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormRealLogarithmicReduction.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigRatio.holds E rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedForm true false⟩

/-- With `a=B=2, C=3, d=x=0` and other coefficients one, the real ratio is nonconstant. -/
private theorem log_ratio_instance_23 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormRealLogarithmicReduction
    let env : String → ℝ := fun v => if v = "d" ∨ v = "x" then 0 else if v = "a" ∨ v = "B" then 2 else if v = "C" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormRealLogarithmicReduction]
  read_log_ratio
  norm_num

end OSR.Rubi
