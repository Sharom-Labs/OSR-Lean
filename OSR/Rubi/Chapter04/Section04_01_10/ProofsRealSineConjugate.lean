module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Real conjugate rationalization of a linear sine denominator -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealSineConjugate

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def sq (v : Expr) := Expr.pow v (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def freq (imaginary : Bool) := if imaginary then mul (.var "f") (.var "fz") else .var "f"
def phase (shifted : Bool) := if shifted then add (.var "e") (mul (.var "k") (.const .pi)) else .var "e"
def trigArg (shifted imaginary : Bool) := add (phase shifted) (mul (freq imaginary) (.var "x"))
def weight := Expr.pow (add (.var "c") (mul (.var "d") (.var "x"))) (.var "m")
def conjugate (shifted imaginary : Bool) := add a (mul (.app1 .neg b) (.app1 .sin (trigArg shifted imaginary)))

def chart (r : CalculusRule) (shifted imaginary : Bool) : CalculusRule :=
  let θ := trigArg shifted imaginary
  let B := sub (sq a) (mul (sq b) (sq (.app1 .sin θ)))
  { r with
    shape := .antiderivRec
    x := "x"
    body := div weight (add a (mul b (.app1 .sin θ)))
    result := sub (mul a (.var "I1")) (mul b (.var "I2"))
    integrals := [("I1", div weight B), ("I2", div (mul weight (.app1 .sin θ)) B)]
    excluded := [conjugate shifted imaginary], offCutReal := [], offCutComplex := []
    description := "Rationalize the affine sine denominator into an even denominator and two real integrals"
    conditions := [.ne b (.int 0), .ne (freq imaginary) (.int 0)] }

open Lean.Parser.Tactic in
macro "read_sine_conjugate" loc:(location)? : tactic =>
  `(tactic| simp [chart, trigArg, weight, conjugate, phase, freq, RealSineConjugate.add, RealSineConjugate.sub,
    RealSineConjugate.mul, RealSineConjugate.div, RealSineConjugate.sq, RealSineConjugate.a, RealSineConjugate.b,
    undefinedAtZerosOf, ConditionHoldsWithPowers, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers,
    Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, intValue_real_two] $[$loc]?)

private theorem decompose {a b u s : ℝ} (h1 : a + b*s ≠ 0) (h2 : a + -(b*s) ≠ 0) :
    a^2-b^2*s^2 ≠ 0 ∧ a*(u/(a^2-b^2*s^2)) - b*(u*s/(a^2-b^2*s^2)) = u/(a+b*s) := by
  have h : a^2-b^2*s^2 = (a+b*s)*(a + -(b*s)) := by ring
  rw [h]
  refine ⟨mul_ne_zero h1 h2, ?_⟩
  have h3 : a - b*s ≠ 0 := h2
  field_simp [h1, h2, h3]
  ring

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (shifted imaginary : Bool) :
    (chart r shifted imaginary).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E)
      (undefinedAtZerosOf (chart r shifted imaginary).body (chart r shifted imaginary).excluded) := by
  cases shifted <;> cases imaginary <;> (intro env hc x hF; read_sine_conjugate at hF ⊢)
  all_goals
    obtain ⟨⟨hP, h1⟩, h2⟩ := hF
    have h3 := (h1.and h2).mono fun _ ⟨hv, hv'⟩ => (decompose (u := 0) hv hv').1
    refine ⟨⟨hP, h3⟩, fun Φ hΦ hΨ => ?_⟩
    exact ((hΦ.const_mul _).fun_sub (hΨ.const_mul _)).congr_deriv
      (decompose h1.self_of_nhds h2.self_of_nhds).2

private theorem isolated (E : HeadInterpretation ℝ) (r : CalculusRule) (shifted imaginary : Bool) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" (chart r shifted imaginary).conditions (chart r shifted imaginary).body
      (chart r shifted imaginary).excluded := by
  cases shifted <;> cases imaginary
  all_goals
    intro env hcs x _ v hv
    obtain rfl := List.mem_singleton.1 hv
    read_sine_conjugate at hcs ⊢
    have hb : -env "b" ≠ 0 := neg_ne_zero.mpr hcs.1
    have hf : env "f" ≠ 0 := by tauto
  case false.false =>
    simpa only [neg_mul, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using
      (TrigAndExpLaws.realWithHeads E).eventually_add_mul_sin_linear_ne_zero
        (env "a") (env "e") hb hf x
  case false.true =>
    have hF : env "f" * env "fz" ≠ 0 := mul_ne_zero hf (by tauto)
    simpa only [neg_mul, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using
      (TrigAndExpLaws.realWithHeads E).eventually_add_mul_sin_linear_ne_zero
        (env "a") (env "e") hb hF x
  case true.false =>
    simpa only [neg_mul, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using
      (TrigAndExpLaws.realWithHeads E).eventually_add_mul_sin_linear_ne_zero
        (env "a") (env "e" + env "k" * Real.pi) hb hf x
  case true.true =>
    have hF : env "f" * env "fz" ≠ 0 := mul_ne_zero hf (by tauto)
    simpa only [neg_mul, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using
      (TrigAndExpLaws.realWithHeads E).eventually_add_mul_sin_linear_ne_zero
        (env "a") (env "e" + env "k" * Real.pi) hb hF x

end RealSineConjugate

/-- Split the weighted reciprocal into a real even and odd sine part. -/
def rubi04_01_10Rule027LinearPowerOverLinearInSinRewritingRealConjugate : CalculusRule :=
  { RealSineConjugate.chart rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting true true with id := "integration.rubi04_01_10Rule027LinearPowerOverLinearInSinRewritingRealConjugate" }

def rubi04_01_10Rule027LinearPowerOverLinearInSinRewritingRealConjugate.heads : List HeadSemantics := []

theorem rubi04_01_10Rule027LinearPowerOverLinearInSinRewritingRealConjugate_holds_real :
    rubi04_01_10Rule027LinearPowerOverLinearInSinRewritingRealConjugate.HoldsForAllExponentsWithHeads rubi04_01_10Rule027LinearPowerOverLinearInSinRewritingRealConjugate.heads .real :=
  ⟨by simp [rubi04_01_10Rule027LinearPowerOverLinearInSinRewritingRealConjugate.heads, AllHeadsHaveMeaning],
    fun E _ => ⟨RealSineConjugate.isolated E rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting true true, RealSineConjugate.holds E rubi04_01_10Rule027LinearPowerOverLinearInSinRewriting true true⟩⟩

/-- At `a=2, e=x=0` and the other parameters one, the ratio has nonzero derivative. -/
private theorem sine_conjugate_instance_27 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_10Rule027LinearPowerOverLinearInSinRewritingRealConjugate
    let env : String → ℝ := fun v => if v = "x" ∨ v = "e" then 0 else if v = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedAtZerosOf r.body r.excluded) := by
  simp only [rubi04_01_10Rule027LinearPowerOverLinearInSinRewritingRealConjugate]
  read_sine_conjugate
  norm_num [RealPowerIsDefined]

/-- Split the weighted reciprocal into a real even and odd sine part. -/
def rubi04_01_10Rule028LinearPowerOverLinearInSinRewritingRealConjugate : CalculusRule :=
  { RealSineConjugate.chart rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting true false with id := "integration.rubi04_01_10Rule028LinearPowerOverLinearInSinRewritingRealConjugate" }

def rubi04_01_10Rule028LinearPowerOverLinearInSinRewritingRealConjugate.heads : List HeadSemantics := []

theorem rubi04_01_10Rule028LinearPowerOverLinearInSinRewritingRealConjugate_holds_real :
    rubi04_01_10Rule028LinearPowerOverLinearInSinRewritingRealConjugate.HoldsForAllExponentsWithHeads rubi04_01_10Rule028LinearPowerOverLinearInSinRewritingRealConjugate.heads .real :=
  ⟨by simp [rubi04_01_10Rule028LinearPowerOverLinearInSinRewritingRealConjugate.heads, AllHeadsHaveMeaning],
    fun E _ => ⟨RealSineConjugate.isolated E rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting true false, RealSineConjugate.holds E rubi04_01_10Rule028LinearPowerOverLinearInSinRewriting true false⟩⟩

/-- At `a=2, e=x=0` and the other parameters one, the ratio has nonzero derivative. -/
private theorem sine_conjugate_instance_28 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_10Rule028LinearPowerOverLinearInSinRewritingRealConjugate
    let env : String → ℝ := fun v => if v = "x" ∨ v = "e" then 0 else if v = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedAtZerosOf r.body r.excluded) := by
  simp only [rubi04_01_10Rule028LinearPowerOverLinearInSinRewritingRealConjugate]
  read_sine_conjugate
  norm_num [RealPowerIsDefined]

/-- Split the weighted reciprocal into a real even and odd sine part. -/
def rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingRealConjugate : CalculusRule :=
  { RealSineConjugate.chart rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting false true with id := "integration.rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingRealConjugate" }

def rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingRealConjugate.heads : List HeadSemantics := []

theorem rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingRealConjugate_holds_real :
    rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingRealConjugate.HoldsForAllExponentsWithHeads rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingRealConjugate.heads .real :=
  ⟨by simp [rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingRealConjugate.heads, AllHeadsHaveMeaning],
    fun E _ => ⟨RealSineConjugate.isolated E rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting false true, RealSineConjugate.holds E rubi04_01_10Rule031LinearPowerOverLinearInSinRewriting false true⟩⟩

/-- At `a=2, e=x=0` and the other parameters one, the ratio has nonzero derivative. -/
private theorem sine_conjugate_instance_31 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingRealConjugate
    let env : String → ℝ := fun v => if v = "x" ∨ v = "e" then 0 else if v = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedAtZerosOf r.body r.excluded) := by
  simp only [rubi04_01_10Rule031LinearPowerOverLinearInSinRewritingRealConjugate]
  read_sine_conjugate
  norm_num [RealPowerIsDefined]

/-- Split the weighted reciprocal into a real even and odd sine part. -/
def rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingRealConjugate : CalculusRule :=
  { RealSineConjugate.chart rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting false false with id := "integration.rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingRealConjugate" }

def rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingRealConjugate.heads : List HeadSemantics := []

theorem rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingRealConjugate_holds_real :
    rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingRealConjugate.HoldsForAllExponentsWithHeads rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingRealConjugate.heads .real :=
  ⟨by simp [rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingRealConjugate.heads, AllHeadsHaveMeaning],
    fun E _ => ⟨RealSineConjugate.isolated E rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting false false, RealSineConjugate.holds E rubi04_01_10Rule032LinearPowerOverLinearInSinRewriting false false⟩⟩

/-- At `a=2, e=x=0` and the other parameters one, the ratio has nonzero derivative. -/
private theorem sine_conjugate_instance_32 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingRealConjugate
    let env : String → ℝ := fun v => if v = "x" ∨ v = "e" then 0 else if v = "a" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedAtZerosOf r.body r.excluded) := by
  simp only [rubi04_01_10Rule032LinearPowerOverLinearInSinRewritingRealConjugate]
  read_sine_conjugate
  norm_num [RealPowerIsDefined]

end OSR.Rubi
