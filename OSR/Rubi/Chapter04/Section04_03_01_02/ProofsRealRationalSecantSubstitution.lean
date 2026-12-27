module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Replace the isotropic secant–tangent closed forms by rational substitutions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealRationalSecant

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def sq (x : Expr) := Expr.pow x (.int 2)
def z := add (.var "e") (mul (.var "f") (.var "x"))
def weight (S T : Expr) : Expr := mul (.pow (mul (.var "d") S) (.var "m"))
  (.pow (add (.var "a") (mul (.var "b") T)) (.var "n"))
def y := add (.app1 .sec z) (.app1 .tan z)
def jac := add (.int 1) (sq (.var "x"))
def k := mul (.int 2) (.var "x")
def chart (r : CalculusRule) (first : Bool) : CalculusRule :=
  { r with
    shape := .antiderivSubst
    x := "x"
    body := weight (.app1 .sec z) (.app1 .tan z)
    result := mul (div (.int 2) (.var "f")) (.var "I1")
    integrals := [("I1", div (weight (div jac k) (div (sub (sq (.var "x")) (.int 1)) k)) jac)]
    substs := [("I1", y)]
    description := "Real rational secant–tangent chart without a square-root sign choice"
    conditions := [.ne (.var "f") (.int 0), if first then .eq (add (.var "m") (.var "n")) (.int 0)
      else .eq (add (div (.var "m") (.int 2)) (.var "n")) (.int 1)] }

private theorem rational_coordinates {z : ℝ} (h : Real.cos z ≠ 0) :
    let S := (Real.cos z)⁻¹
    let T := Real.tan z
    let Y := S + T
    Y ≠ 0 ∧ (1 + Y ^ 2) / (2 * Y) = S ∧ (Y ^ 2 - 1) / (2 * Y) = T := by
  intro S T Y
  have hst : S ^ 2 - T ^ 2 = 1 := by
    dsimp [S, T]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [h]
    nlinarith [Real.sin_sq_add_cos_sq z]
  have hy : Y * (S - T) = 1 := by dsimp [Y]; linear_combination hst
  have hz : Y ≠ 0 := left_ne_zero_of_mul (show Y * (S - T) ≠ 0 by rw [hy]; norm_num)
  refine ⟨hz, ?_, ?_⟩
  · apply (div_eq_iff (mul_ne_zero (by norm_num) hz)).2
    change 1 + (S + T)^2 = S * (2 * (S + T))
    linear_combination -hst
  · apply (div_eq_iff (mul_ne_zero (by norm_num) hz)).2
    change (S + T)^2 - 1 = T * (2 * (S + T))
    linear_combination hst

private theorem chart_derivative {e f x : ℝ} (hz : Real.cos (e + f * x) ≠ 0) :
    let Y := fun v => (Real.cos (e + f * v))⁻¹ + Real.tan (e + f * v)
    HasStrictDerivAt Y (f * (1 + Y x ^ 2) / 2) x := by
  intro Y
  have hL := ((hasStrictDerivAt_id x).const_mul f).const_add e
  have hC := (Real.hasStrictDerivAt_cos (e + f * x)).comp x hL
  have hS := (hasStrictDerivAt_inv hz).comp x hC
  have hT := (Real.hasStrictDerivAt_tan hz).comp x hL
  refine (hS.fun_add hT).congr_deriv ?_
  have hst := (rational_coordinates hz).2.1
  change (1 + Y x ^ 2) / (2 * Y x) = _ at hst
  have hY := (rational_coordinates hz).1
  have he := (div_eq_iff (mul_ne_zero (by norm_num) hY)).1 hst
  dsimp [Y] at he ⊢
  rw [he, Real.tan_eq_sin_div_cos]
  field_simp [hz]
  ring

open Lean.Parser.Tactic in
macro "read_secant_chart" loc:(location)? : tactic =>
  `(tactic| simp [chart, y, z, weight, jac, k, RealRationalSecant.add, RealRationalSecant.sub,
    RealRationalSecant.mul, RealRationalSecant.div, RealRationalSecant.sq, ConditionHoldsWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, DefinedWithPowers,
    evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, intValue_real_two, RealFunctions.sec] $[$loc]?)

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (first : Bool) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" (chart r first).conditions (chart r first).body
      (chart r first).result (chart r first).integrals (chart r first).substs := by
  refine substitutionHoldsForAllExponents_of_local ?_
  cases first <;> (intro env hc x hF; read_secant_chart at hc hF ⊢)
  all_goals
    obtain ⟨hf, _⟩ := hc
    have hC := hF.1.1
    have H := chart_derivative hC.self_of_nhds
    let Y := fun v => (Real.cos (env "e" + env "f" * v))⁻¹ + Real.tan (env "e" + env "f" * v)
    change HasStrictDerivAt Y (env "f" * (1 + Y x ^ 2) / 2) x at H
    have hJ (v : ℝ) : 0 < 1 + Y v ^ 2 := by positivity
    have coord v (hv : Real.cos (env "e" + env "f" * v) ≠ 0) :
        Y v ≠ 0 ∧ (1 + Y v ^ 2) / (2 * Y v) = (Real.cos (env "e" + env "f" * v))⁻¹ ∧
          (Y v ^ 2 - 1) / (2 * Y v) = Real.tan (env "e" + env "f" * v) := rational_coordinates hv
    refine ⟨hC, 2 / env "f", env "f" * (1 + Y x ^ 2) / 2, H, by positivity, ?_, ?_, ?_⟩
    · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, .of_forall fun v => (hJ v).ne'⟩
      · exact hC.mono fun v hv => (coord v hv).1
      · filter_upwards [hC, hF.1.2] with v hv hp
        change RealPowerIsDefined (env "d" * ((1 + Y v ^ 2) / (2 * Y v))) (env "m")
        rwa [(coord v hv).2.1]
      · exact hC.mono fun v hv => (coord v hv).1
      · filter_upwards [hC, hF.2.2] with v hv hp
        change RealPowerIsDefined (env "a" + env "b" * ((Y v ^ 2 - 1) / (2 * Y v))) (env "n")
        rwa [(coord v hv).2.2]
    · obtain ⟨_, hs, ht⟩ := coord x hC.self_of_nhds
      rw [show (Real.cos (env "e" + env "f" * x))⁻¹ + Real.tan (env "e" + env "f" * x) = Y x from rfl, hs, ht]
      field_simp [hf, (hJ x).ne']
    · intro Φ v
      simp [hf]

end RealRationalSecant


/-- Replace the isotropic formula by an algebraic integral without fixing the exponents. -/
def rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution : CalculusRule :=
  { RealRationalSecant.chart rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm true with
    id := "integration.rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution" }

def rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution_holds_real :
    rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution.heads .real := .of_off_all_cuts_real <|
  ⟨by simp [rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution.heads, AllHeadsHaveMeaning],
    fun E _ => RealRationalSecant.chart_holds E rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm true⟩

/-- At `e=x=0`, `m=2, n=-2`, and the remaining coefficients all one, the integrand has derivative `-2`. -/
private theorem rational_secant_instance_3 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution
    let env : String → ℝ := fun s => if s = "e" ∨ s = "x" then 0 else if s = "m" then 2 else if s = "n" then -2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution]
  read_secant_chart
  norm_num [RealPowerIsDefined]

/-- Replace the isotropic formula by an algebraic integral without fixing the exponents. -/
def rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution : CalculusRule :=
  { RealRationalSecant.chart rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm false with
    id := "integration.rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution" }

def rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution_holds_real :
    rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution.heads .real := .of_off_all_cuts_real <|
  ⟨by simp [rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution.heads, AllHeadsHaveMeaning],
    fun E _ => RealRationalSecant.chart_holds E rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm false⟩

/-- At `e=x=0`, `m=-2, n=2`, and the remaining coefficients all one, the integrand has derivative `2`. -/
private theorem rational_secant_instance_8 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution
    let env : String → ℝ := fun s => if s = "e" ∨ s = "x" then 0 else if s = "m" then -2 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealRationalSubstitution]
  read_secant_chart
  norm_num [RealPowerIsDefined]

end OSR.Rubi
