module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076
public import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Remove the constant phase in real powered-angle sine and cosine integrals -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealConstantPhase

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def arg (weighted : Bool) :=
  let x := Expr.var "x"
  let u := if weighted then x else add (.var "e") (mul (.var "f") x)
  mul (.var "d") (.pow u (.var "n"))
def weight (weighted : Bool) :=
  if weighted then Expr.pow (mul (.var "e") (.var "x")) (.var "m") else .int 1

def chart (r : CalculusRule) (cosine weighted : Bool) : CalculusRule :=
  let z := arg weighted
  let c := Expr.var "c"
  let i := Expr.var "I1"
  let j := Expr.var "I2"
  { r with
    shape := .antiderivRec
    x := "x"
    body := mul (weight weighted) (.app1 (if cosine then .cos else .sin) (add c z))
    result := if cosine then sub (mul (.app1 .cos c) i) (mul (.app1 .sin c) j)
      else add (mul (.app1 .sin c) i) (mul (.app1 .cos c) j)
    integrals := [("I1", mul (weight weighted) (.app1 .cos z)), ("I2", mul (weight weighted) (.app1 .sin z))]
    description := "Remove a constant trigonometric phase using the real addition formula"
    conditions := [] }

open Lean.Parser.Tactic in
macro "read_constant_phase" loc:(location)? : tactic =>
  `(tactic| simp [chart, arg, weight, RealConstantPhase.add, RealConstantPhase.sub, RealConstantPhase.mul,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cosine weighted : Bool) :
    (chart r cosine weighted).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r cosine weighted).body := by
  cases cosine <;> cases weighted <;> (intro env _ x hF; read_constant_phase at hF ⊢)
  all_goals
    refine ⟨hF, fun Φ hΦ hΨ => ?_⟩
    first
    | exact ((hΦ.const_mul (Real.sin (env "c"))).fun_add (hΨ.const_mul (Real.cos (env "c")))).congr_deriv
        (by rw [Real.sin_add] <;> ring)
    | exact ((hΦ.const_mul (Real.cos (env "c"))).fun_sub (hΨ.const_mul (Real.sin (env "c")))).congr_deriv
        (by rw [Real.cos_add] <;> ring)

end RealConstantPhase

/-- Expand around the zero-phase sine and cosine without complex coefficients. -/
def rubi04_01_12Rule005SinOfBinomialInLinearExpansionRealPhaseSplit : CalculusRule :=
  { RealConstantPhase.chart rubi04_01_12Rule005SinOfBinomialInLinearExpansion false false with id := "integration.rubi04_01_12Rule005SinOfBinomialInLinearExpansionRealPhaseSplit" }

def rubi04_01_12Rule005SinOfBinomialInLinearExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_01_12Rule005SinOfBinomialInLinearExpansionRealPhaseSplit_holds_real :
    rubi04_01_12Rule005SinOfBinomialInLinearExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_01_12Rule005SinOfBinomialInLinearExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_01_12Rule005SinOfBinomialInLinearExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning], fun E _ => RealConstantPhase.holds E rubi04_01_12Rule005SinOfBinomialInLinearExpansion false false⟩

/-- At `x=π/2` and unit scale and exponents, the integrand has nonzero derivative. -/
private theorem phase_split_instance_5 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_12Rule005SinOfBinomialInLinearExpansionRealPhaseSplit
    let env : String → ℝ := fun v => if v = "x" then Real.pi / 2 else if v = "c" then Real.pi / 2 - 1 else 1
    DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_12Rule005SinOfBinomialInLinearExpansionRealPhaseSplit]
  read_constant_phase
  exact .inl (by positivity)

/-- Expand around the zero-phase sine and cosine without complex coefficients. -/
def rubi04_01_12Rule006CosOfBinomialInLinearExpansionRealPhaseSplit : CalculusRule :=
  { RealConstantPhase.chart rubi04_01_12Rule006CosOfBinomialInLinearExpansion true false with id := "integration.rubi04_01_12Rule006CosOfBinomialInLinearExpansionRealPhaseSplit" }

def rubi04_01_12Rule006CosOfBinomialInLinearExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_01_12Rule006CosOfBinomialInLinearExpansionRealPhaseSplit_holds_real :
    rubi04_01_12Rule006CosOfBinomialInLinearExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_01_12Rule006CosOfBinomialInLinearExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_01_12Rule006CosOfBinomialInLinearExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning], fun E _ => RealConstantPhase.holds E rubi04_01_12Rule006CosOfBinomialInLinearExpansion true false⟩

/-- At `x=π/2` and unit scale and exponents, the integrand has nonzero derivative. -/
private theorem phase_split_instance_6 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_12Rule006CosOfBinomialInLinearExpansionRealPhaseSplit
    let env : String → ℝ := fun v => if v = "x" then Real.pi / 2 else if v = "c" then -1 else 1
    DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_12Rule006CosOfBinomialInLinearExpansionRealPhaseSplit]
  read_constant_phase
  exact .inl (by positivity)

/-- Expand around the zero-phase sine and cosine without complex coefficients. -/
def rubi04_01_12Rule015SinOfBinomialInLinearExpansionRealPhaseSplit : CalculusRule :=
  { RealConstantPhase.chart rubi04_01_12Rule015SinOfBinomialInLinearExpansion false false with id := "integration.rubi04_01_12Rule015SinOfBinomialInLinearExpansionRealPhaseSplit" }

def rubi04_01_12Rule015SinOfBinomialInLinearExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_01_12Rule015SinOfBinomialInLinearExpansionRealPhaseSplit_holds_real :
    rubi04_01_12Rule015SinOfBinomialInLinearExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_01_12Rule015SinOfBinomialInLinearExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_01_12Rule015SinOfBinomialInLinearExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning], fun E _ => RealConstantPhase.holds E rubi04_01_12Rule015SinOfBinomialInLinearExpansion false false⟩

/-- At `x=π/2` and unit scale and exponents, the integrand has nonzero derivative. -/
private theorem phase_split_instance_15 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_12Rule015SinOfBinomialInLinearExpansionRealPhaseSplit
    let env : String → ℝ := fun v => if v = "x" then Real.pi / 2 else if v = "c" then Real.pi / 2 - 1 else 1
    DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_12Rule015SinOfBinomialInLinearExpansionRealPhaseSplit]
  read_constant_phase
  exact .inl (by positivity)

/-- Expand around the zero-phase sine and cosine without complex coefficients. -/
def rubi04_01_12Rule016CosOfBinomialInLinearExpansionRealPhaseSplit : CalculusRule :=
  { RealConstantPhase.chart rubi04_01_12Rule016CosOfBinomialInLinearExpansion true false with id := "integration.rubi04_01_12Rule016CosOfBinomialInLinearExpansionRealPhaseSplit" }

def rubi04_01_12Rule016CosOfBinomialInLinearExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_01_12Rule016CosOfBinomialInLinearExpansionRealPhaseSplit_holds_real :
    rubi04_01_12Rule016CosOfBinomialInLinearExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_01_12Rule016CosOfBinomialInLinearExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_01_12Rule016CosOfBinomialInLinearExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning], fun E _ => RealConstantPhase.holds E rubi04_01_12Rule016CosOfBinomialInLinearExpansion true false⟩

/-- At `x=π/2` and unit scale and exponents, the integrand has nonzero derivative. -/
private theorem phase_split_instance_16 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_12Rule016CosOfBinomialInLinearExpansionRealPhaseSplit
    let env : String → ℝ := fun v => if v = "x" then Real.pi / 2 else if v = "c" then -1 else 1
    DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_12Rule016CosOfBinomialInLinearExpansionRealPhaseSplit]
  read_constant_phase
  exact .inl (by positivity)

/-- Expand around the zero-phase sine and cosine without complex coefficients. -/
def rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansionRealPhaseSplit : CalculusRule :=
  { RealConstantPhase.chart rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion false true with id := "integration.rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansionRealPhaseSplit" }

def rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansionRealPhaseSplit_holds_real :
    rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning], fun E _ => RealConstantPhase.holds E rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion false true⟩

/-- At `x=π/2` and unit scale and exponents, the integrand has nonzero derivative. -/
private theorem phase_split_instance_39 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansionRealPhaseSplit
    let env : String → ℝ := fun v => if v = "x" then Real.pi / 2 else if v = "c" then Real.pi / 2 else 1
    DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansionRealPhaseSplit]
  read_constant_phase
  exact .inl (by positivity)

/-- Expand around the zero-phase sine and cosine without complex coefficients. -/
def rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionRealPhaseSplit : CalculusRule :=
  { RealConstantPhase.chart rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion true true with id := "integration.rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionRealPhaseSplit" }

def rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionRealPhaseSplit_holds_real :
    rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning], fun E _ => RealConstantPhase.holds E rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion true true⟩

/-- At `x=π/2` and unit scale and exponents, the integrand has nonzero derivative. -/
private theorem phase_split_instance_40 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionRealPhaseSplit
    let env : String → ℝ := fun v => if v = "x" then Real.pi / 2 else if v = "c" then Real.pi else 1
    DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansionRealPhaseSplit]
  read_constant_phase
  exact .inl (by positivity)

/-- Expand around the zero-phase sine and cosine without complex coefficients. -/
def rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionRealPhaseSplit : CalculusRule :=
  { RealConstantPhase.chart rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion false true with id := "integration.rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionRealPhaseSplit" }

def rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionRealPhaseSplit_holds_real :
    rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning], fun E _ => RealConstantPhase.holds E rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansion false true⟩

/-- At `x=π/2` and unit scale and exponents, the integrand has nonzero derivative. -/
private theorem phase_split_instance_73 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionRealPhaseSplit
    let env : String → ℝ := fun v => if v = "x" then Real.pi / 2 else if v = "c" then Real.pi / 2 else 1
    DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_12Rule073XPowerTimesSinOfBinomialExpansionRealPhaseSplit]
  read_constant_phase
  exact .inl (by positivity)

/-- Expand around the zero-phase sine and cosine without complex coefficients. -/
def rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionRealPhaseSplit : CalculusRule :=
  { RealConstantPhase.chart rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion true true with id := "integration.rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionRealPhaseSplit" }

def rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionRealPhaseSplit.heads : List HeadSemantics := []

theorem rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionRealPhaseSplit_holds_real :
    rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionRealPhaseSplit.HoldsForAllExponentsWithHeads rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionRealPhaseSplit.heads .real :=
  ⟨by simp [rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionRealPhaseSplit.heads, AllHeadsHaveMeaning], fun E _ => RealConstantPhase.holds E rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansion true true⟩

/-- At `x=π/2` and unit scale and exponents, the integrand has nonzero derivative. -/
private theorem phase_split_instance_74 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionRealPhaseSplit
    let env : String → ℝ := fun v => if v = "x" then Real.pi / 2 else if v = "c" then Real.pi else 1
    DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_12Rule074XPowerTimesCosOfBinomialExpansionRealPhaseSplit]
  read_constant_phase
  exact .inl (by positivity)

end OSR.Rubi
