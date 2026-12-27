module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules009To046
public import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Remove the logarithmic argument by a real exponential change of variable -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealLogarithmicTrigPowers

def x := Expr.var "x"
def mul := Expr.app2 .mul
def log := Expr.app1 .ln x
def exp := Expr.app1 .exp x

inductive Base where
  | sin | cos | tan | cot | sec | csc

def Base.op : Base → UnaryOperation
  | .sin => .sin | .cos => .cos | .tan => .tan | .cot => .cot | .sec => .sec | .csc => .csc

def profile (op : Base) (v : Expr) : Expr :=
  .pow (.app1 op.op (mul (.var "d") (.app2 .add (.var "a") (mul (.var "b") v)))) (.var "p")

def input (op : Base) (weighted : Bool) : Expr :=
  let H := profile op log
  if weighted then mul (.pow (mul (.var "e") x) (.var "m")) H else H

def transformed (op : Base) (weighted : Bool) : Expr :=
  let H := profile op x
  mul exp (if weighted then mul (.pow (mul (.var "e") exp) (.var "m")) H else H)

def chart (r : CalculusRule) (op : Base) (weighted : Bool) : CalculusRule :=
  { r with
    shape := .antiderivSubst
    x := "x"
    body := input op weighted
    result := .var "I1"
    integrals := [("I1", transformed op weighted)]
    substs := [("I1", log)]
    description := "Use a logarithm as integration variable, preserving the real trigonometric power"
    conditions := [] }

open Lean.Parser.Tactic in
macro "read_log_chart" loc:(location)? : tactic =>
  `(tactic| simp [input, transformed, profile, Base.op, RealLogarithmicTrigPowers.x, mul, log, exp,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    substitutedValueAtWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (op : Base) (weighted : Bool) :
    (chart r op weighted).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r op weighted).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart]
  cases op <;> cases weighted <;> intro env _ t hF
  all_goals
    read_log_chart at hF ⊢
    simp only [← eventually_and] at hF ⊢
    have hPos : ∀ᶠ v in 𝓝 t, 0 < v := hF.mono fun _ hv => by casesm* _ ∧ _; assumption
    have ht : 0 < t := hPos.self_of_nhds
    have hExp : Tendsto Real.exp (𝓝 (Real.log t)) (𝓝 t) := by
      simpa only [Real.exp_log ht] using (Real.continuous_exp.continuousAt : ContinuousAt Real.exp (Real.log t)).tendsto
    refine ⟨⟨hPos, ?_⟩, fun Φ hΦ => ?_⟩
    · filter_upwards [hExp.eventually hF] with v hv
      simp only [Real.log_exp, Real.exp_pos, true_and, and_true] at hv
      try casesm* _ ∧ _
      repeat' first | assumption | constructor
    · rw [Real.exp_log ht] at hΦ
      exact ((hΦ.comp t (Real.hasDerivAt_log ht.ne')).congr_deriv (by field_simp [ht.ne']))

end RealLogarithmicTrigPowers

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule005PowerOfSinOfLinearInLogRewriting .sin false with
    id := "integration.rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule005PowerOfSinOfLinearInLogRewriting .sin false⟩

private theorem log_sin_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule006PowerOfCosOfLinearInLogRewriting .cos false with
    id := "integration.rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule006PowerOfCosOfLinearInLogRewriting .cos false⟩

private theorem log_cos_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule009PowerOfSinOfLinearInLogRewriting .sin false with
    id := "integration.rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule009PowerOfSinOfLinearInLogRewriting .sin false⟩

private theorem log_sin_fractional_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then (1 / 2) else 1
    DefinedWithPowers I P env rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule009PowerOfSinOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule010PowerOfCosOfLinearInLogRewriting .cos false with
    id := "integration.rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule010PowerOfCosOfLinearInLogRewriting .cos false⟩

private theorem log_cos_fractional_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then (1 / 2) else 1
    DefinedWithPowers I P env rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule010PowerOfCosOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewriting .sin true with
    id := "integration.rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewriting .sin true⟩

private theorem log_sin_weight_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewriting .cos true with
    id := "integration.rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewriting .cos true⟩

private theorem log_cos_weight_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewriting .sin true with
    id := "integration.rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewriting .sin true⟩

private theorem log_sin_weight_fractional_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then (1 / 2) else 1
    DefinedWithPowers I P env rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule021XPowerTimesPowerOfSinOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewriting .cos true with
    id := "integration.rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewriting .cos true⟩

private theorem log_cos_weight_fractional_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then (1 / 2) else 1
    DefinedWithPowers I P env rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule022XPowerTimesPowerOfCosOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule029PowerOfTanOfLinearInLogRewriting .tan false with
    id := "integration.rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule029PowerOfTanOfLinearInLogRewriting .tan false⟩

private theorem log_tan_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule030PowerOfCotOfLinearInLogRewriting .cot false with
    id := "integration.rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule030PowerOfCotOfLinearInLogRewriting .cot false⟩

private theorem log_cot_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewriting .tan true with
    id := "integration.rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewriting .tan true⟩

private theorem log_tan_weight_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]

/-- Substitute `t = ln x` and integrate the real affine-phase power against the exponential Jacobian. -/
def rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewriting .cot true with
    id := "integration.rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewriting .cot true⟩

private theorem log_cot_weight_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.tan_pi_div_four, Real.cot_eq_cos_div_sin]


/-- Substitute `t = ln x` and keep the reciprocal trigonometric power real. -/
def rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule037PowerOfSecOfLinearInLogRewriting .sec false with
    id := "integration.rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule037PowerOfSecOfLinearInLogRewriting .sec false⟩

private theorem log_sec_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, RealFunctions.sec, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Substitute `t = ln x` and keep the reciprocal trigonometric power real. -/
def rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule038PowerOfCscOfLinearInLogRewriting .csc false with
    id := "integration.rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule038PowerOfCscOfLinearInLogRewriting .csc false⟩

private theorem log_csc_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, RealFunctions.sec, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Substitute `t = ln x` and keep the reciprocal trigonometric power real. -/
def rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule039PowerOfSecOfLinearInLogRewriting .sec false with
    id := "integration.rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule039PowerOfSecOfLinearInLogRewriting .sec false⟩

private theorem log_sec_fractional_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then (1 / 2) else 1
    DefinedWithPowers I P env rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule039PowerOfSecOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, RealFunctions.sec, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Substitute `t = ln x` and keep the reciprocal trigonometric power real. -/
def rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule040PowerOfCscOfLinearInLogRewriting .csc false with
    id := "integration.rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule040PowerOfCscOfLinearInLogRewriting .csc false⟩

private theorem log_csc_fractional_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then (1 / 2) else 1
    DefinedWithPowers I P env rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule040PowerOfCscOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, RealFunctions.sec, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Substitute `t = ln x` and keep the reciprocal trigonometric power real. -/
def rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewriting .sec true with
    id := "integration.rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewriting .sec true⟩

private theorem log_sec_weight_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, RealFunctions.sec, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Substitute `t = ln x` and keep the reciprocal trigonometric power real. -/
def rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewriting .csc true with
    id := "integration.rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewriting .csc true⟩

private theorem log_csc_weight_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then 3 else 1
    DefinedWithPowers I P env rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, RealFunctions.sec, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Substitute `t = ln x` and keep the reciprocal trigonometric power real. -/
def rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewriting .sec true with
    id := "integration.rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewriting .sec true⟩

private theorem log_sec_weight_fractional_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then (1 / 2) else 1
    DefinedWithPowers I P env rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule045XPowerTimesPowerOfSecOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, RealFunctions.sec, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four]

/-- Substitute `t = ln x` and keep the reciprocal trigonometric power real. -/
def rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate : CalculusRule :=
  { RealLogarithmicTrigPowers.chart rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewriting .csc true with
    id := "integration.rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate" }

def rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads : List HeadSemantics := []

theorem rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate_holds_real :
    rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.HoldsForAllExponentsWithHeads rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads .real :=
  ⟨by simp [rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.heads, AllHeadsHaveMeaning],
    fun E _ => RealLogarithmicTrigPowers.holds E rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewriting .csc true⟩

private theorem log_csc_weight_fractional_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "a" then Real.pi / 4 else if v = "p" then (1 / 2) else 1
    DefinedWithPowers I P env rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate.body := by
  simp only [rubi04_07_08Rule046XPowerTimesPowerOfCscOfLinearInLogRewritingRealLogCoordinate, RealLogarithmicTrigPowers.chart]
  read_log_chart
  norm_num [RealPowerIsDefined, RealFunctions.sec, RealFunctions.csc, Real.sin_pi_div_four, Real.cos_pi_div_four]

end OSR.Rubi
