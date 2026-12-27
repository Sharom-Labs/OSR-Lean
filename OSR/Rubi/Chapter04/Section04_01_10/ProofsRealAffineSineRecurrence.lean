module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules009To032
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Lower a power of an affine factor multiplying a sine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealAffineSineRecurrence

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def div := Expr.app2 .div
def d := Expr.var "d"
def f := Expr.var "f"
def m := Expr.var "m"
def u := add (.var "c") (mul d (.var "x"))
def phase (shift : Bool) := if shift then add (.var "e") (mul (.var "k") (.const .pi)) else .var "e"
def arg (shift : Bool) := add (phase shift) (mul f (.var "x"))
def weighted (j : Expr) (g : UnaryOperation) (shift : Bool) := mul (.pow u j) (.app1 g (arg shift))

def chart (r : CalculusRule) (shift : Bool) : CalculusRule :=
  { r with
    shape := .antiderivRec
    x := "x"
    body := weighted m .sin shift
    result := sub (mul (div (mul m d) f) (.var "I1")) (div (weighted m .cos shift) f)
    integrals := [("I1", weighted (sub m (.int 1)) .cos shift)]
    description := "Real integration by parts lowering the affine exponent and replacing sine by cosine"
    conditions := [.ne f (.int 0)] }

open Lean.Parser.Tactic in
macro "read_affine_sine" loc:(location)? : tactic =>
  `(tactic| simp [chart, weighted, u, arg, phase, RealAffineSineRecurrence.add, RealAffineSineRecurrence.mul,
    RealAffineSineRecurrence.sub, RealAffineSineRecurrence.div, RealAffineSineRecurrence.d,
    RealAffineSineRecurrence.f, RealAffineSineRecurrence.m, ConditionHoldsWithPowers, assignmentWithIntegralValues,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow] $[$loc]?)

private theorem lower {c d e f m x : ℝ} {Φ : ℝ → ℝ} (hf : f ≠ 0)
    (hU : RealPowerIsDefined (c + d*x) m)
    (hΦ : HasDerivAt Φ ((c + d*x) ^ (m - 1) * Real.cos (e + f*x)) x) :
    HasDerivAt (fun v => (m*d/f)*Φ v - (c+d*v)^m*Real.cos (e+f*v)/f)
      ((c+d*x)^m*Real.sin (e+f*x)) x := by
  have hu := ((hasDerivAt_id' x).const_mul d).const_add c
  have hz := ((hasDerivAt_id' x).const_mul f).const_add e
  have hp := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun v => c + d*v) (t := x) hU hu
  have eq : (c + d*x) ^ (m - 1) = (c+d*x)^m * (c+d*x)⁻¹ := by
    simpa [sub_eq_add_neg, PowerExtension.real] using
      PowerDerivativeLaws.real.pow_add_int (c+d*x) m (-1) hU.ne_zero
  refine ((hΦ.const_mul (m*d/f)).fun_sub ((hp.fun_mul hz.cos).div_const f)).congr_deriv ?_
  simp only [PowerExtension.real, id_eq, mul_one] at *
  rw [eq]
  field_simp [hf, hU.ne_zero]
  ring

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (shift : Bool) :
    (chart r shift).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r shift).body := by
  cases shift <;> (intro env hc x hF; read_affine_sine at hc hF ⊢)
  all_goals
    refine ⟨hF.mono (fun _ h => by simpa [sub_eq_add_neg] using h.sub_int 1), fun Φ hΦ => ⟨⟨hc, hF, hc⟩, ?_⟩⟩
    exact lower hc hF.self_of_nhds hΦ

end RealAffineSineRecurrence

/-- Lower the affine factor by parts, keeping every operand real. -/
def rubi04_01_10Rule012LinearPowerTimesSinExpansionRealParts : CalculusRule :=
  { RealAffineSineRecurrence.chart rubi04_01_10Rule012LinearPowerTimesSinExpansion true with id := "integration.rubi04_01_10Rule012LinearPowerTimesSinExpansionRealParts" }

def rubi04_01_10Rule012LinearPowerTimesSinExpansionRealParts.heads : List HeadSemantics := []

theorem rubi04_01_10Rule012LinearPowerTimesSinExpansionRealParts_holds_real :
    rubi04_01_10Rule012LinearPowerTimesSinExpansionRealParts.HoldsForAllExponentsWithHeads rubi04_01_10Rule012LinearPowerTimesSinExpansionRealParts.heads .real :=
  ⟨by simp [rubi04_01_10Rule012LinearPowerTimesSinExpansionRealParts.heads, AllHeadsHaveMeaning], fun E _ => RealAffineSineRecurrence.holds E rubi04_01_10Rule012LinearPowerTimesSinExpansion true⟩

/-- At `c=d=f=m=1, e=x=0, k=1`, the integrand has nonzero derivative. -/
private theorem affine_sine_instance_12 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_10Rule012LinearPowerTimesSinExpansionRealParts
    let env : String → ℝ := fun v => if v = "x" ∨ v = "e" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_10Rule012LinearPowerTimesSinExpansionRealParts]
  read_affine_sine
  norm_num [RealPowerIsDefined]

/-- Lower the affine factor by parts, keeping every operand real. -/
def rubi04_01_10Rule013LinearPowerTimesSinExpansionRealParts : CalculusRule :=
  { RealAffineSineRecurrence.chart rubi04_01_10Rule013LinearPowerTimesSinExpansion false with id := "integration.rubi04_01_10Rule013LinearPowerTimesSinExpansionRealParts" }

def rubi04_01_10Rule013LinearPowerTimesSinExpansionRealParts.heads : List HeadSemantics := []

theorem rubi04_01_10Rule013LinearPowerTimesSinExpansionRealParts_holds_real :
    rubi04_01_10Rule013LinearPowerTimesSinExpansionRealParts.HoldsForAllExponentsWithHeads rubi04_01_10Rule013LinearPowerTimesSinExpansionRealParts.heads .real :=
  ⟨by simp [rubi04_01_10Rule013LinearPowerTimesSinExpansionRealParts.heads, AllHeadsHaveMeaning], fun E _ => RealAffineSineRecurrence.holds E rubi04_01_10Rule013LinearPowerTimesSinExpansion false⟩

/-- At `c=d=f=m=1, e=x=0, k=1`, the integrand has nonzero derivative. -/
private theorem affine_sine_instance_13 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_10Rule013LinearPowerTimesSinExpansionRealParts
    let env : String → ℝ := fun v => if v = "x" ∨ v = "e" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_10Rule013LinearPowerTimesSinExpansionRealParts]
  read_affine_sine
  norm_num [RealPowerIsDefined]

end OSR.Rubi
