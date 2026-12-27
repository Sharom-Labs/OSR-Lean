module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_01.StatedRules001To015
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Real affine-tangent power recurrences in both directions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealTangentPowerRecurrence
set_option linter.unusedSimpArgs false

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def inv (u : Expr) := Expr.pow u (.int (-1))
def a := Expr.var "a"
def b := Expr.var "b"
def d := Expr.var "d"
def n := Expr.var "n"
def z := add (.var "c") (mul d (.var "x"))
def u := add a (mul b (.app1 .tan z))
def Δ := add (.pow a (.int 2)) (.pow b (.int 2))
def order (k : ℤ) := add n (.int k)
def p (k : ℤ) := Expr.pow u (order k)

def chart (r : CalculusRule) (raiseOrder : Bool) : CalculusRule :=
  let k : ℤ := if raiseOrder then 1 else -1
  let coeff := mul b (inv (mul d (order k)))
  let lower := add (mul coeff (p k)) (sub (mul (mul (.int 2) a) (.var "I1")) (mul Δ (.var "I2")))
  let upper := mul (inv Δ) (add (mul coeff (p k)) (sub (mul (mul (.int 2) a) (.var "I1")) (.var "I2")))
  { r with
    shape := .antiderivRec
    x := "x"
    body := .pow u n
    result := if raiseOrder then upper else lower
    integrals := [("I1", p k), ("I2", p (2*k))]
    description := "Real affine-tangent recurrence retaining the quadratic constant term"
    conditions := [.ne d (.int 0), .ne (order k) (.int 0)] }

open Lean.Parser.Tactic in
macro "read_power_recurrence" loc:(location)? : tactic =>
  `(tactic| simp [chart, p, order, Δ, u, z, RealTangentPowerRecurrence.add,
    RealTangentPowerRecurrence.mul, RealTangentPowerRecurrence.sub, RealTangentPowerRecurrence.inv,
    RealTangentPowerRecurrence.a, RealTangentPowerRecurrence.b, RealTangentPowerRecurrence.d,
    RealTangentPowerRecurrence.n, ConditionHoldsWithPowers, assignmentWithIntegralValues,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, Real.rpow_two,
    Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] $[$loc]?)

private theorem derivative {a b c d q x : ℝ} (hC : Real.cos (c + d * x) ≠ 0)
    (hU : RealPowerIsDefined (a + b * Real.tan (c + d * x)) q) :
    let t := Real.tan (c + d * x)
    let u := a + b * t
    HasDerivAt (fun v => (a + b * Real.tan (c + d * v)) ^ q)
      (u ^ q * q * u⁻¹ * (b * d * (1 + t ^ 2))) x := by
  have h := (hasDerivAt_real_fieldInterpretation_tan_linear c d x hC).const_mul b |>.const_add a
  refine (PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun v => a + b * Real.tan (c + d * v)) (t := x) (p := q) hU h).congr_deriv ?_
  simp only [FieldInterpretation.real, PowerExtension.real, div_eq_mul_inv]
  ring

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (raiseOrder : Bool) :
    (chart r raiseOrder).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r raiseOrder).body := by
  cases raiseOrder <;> (intro env hc x hF; read_power_recurrence at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "d" = d, env "c" = c, env "n" = n at *
    obtain ⟨hd, hn⟩ := hc
    have hC := hF.1
    have hU := hF.2
    have hz := hU.self_of_nhds.ne_zero
    have hs : a ^ 2 + b ^ 2 ≠ 0 := by
      intro h
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact hz (by simp [ha, hb])
    have hshift (k : ℤ) : ∀ᶠ v in 𝓝 x,
        RealPowerIsDefined (a + b * Real.tan (c + d * v)) (n + k) :=
      hU.mono fun _ h => PowerDerivativeLaws.real.defined_add_int k h
    have hp (k : ℤ) : (a + b * Real.tan (c + d * x)) ^ (n + (k : ℝ)) =
        (a + b * Real.tan (c + d * x)) ^ n * (a + b * Real.tan (c + d * x)) ^ k :=
      PowerDerivativeLaws.real.pow_add_int _ n k hz
    have h₁ := hshift 1
    have h₂ := hshift 2
    have hm₁ := hshift (-1)
    have hm₂ := hshift (-2)
    simp only [Int.cast_one, Int.cast_neg, Int.cast_ofNat] at h₁ h₂ hm₁ hm₂
    refine ⟨?_, fun Φ hI1 hI2 => ⟨?_, ?_⟩⟩
    · simp [hC, h₁, h₂, hm₁, hm₂]
    · simp [hC, hd, hn, h₁, hm₁, hs]
  case false.refine_3 =>
    have hD := (derivative hC.self_of_nhds hm₁.self_of_nhds).const_mul (b * ((n + -1)⁻¹ * d⁻¹))
    refine (hD.fun_add ((hI1.const_mul (2 * a)).fun_sub (hI2.const_mul (a ^ 2 + b ^ 2)))).congr_deriv ?_
    simp only [show (-1 : ℝ) = ↑(-1 : ℤ) by norm_num, show (-2 : ℝ) = ↑(-2 : ℤ) by norm_num, hp, PowerExtension.real, zpow_neg, zpow_one, zpow_ofNat]
    generalize Real.tan (c + d * x) = t at hz ⊢
    field_simp [hd, hn, hz]
    ring
  case true.refine_3 =>
    have hD := (derivative hC.self_of_nhds h₁.self_of_nhds).const_mul (b * ((n + 1)⁻¹ * d⁻¹))
    refine ((hD.fun_add ((hI1.const_mul (2 * a)).fun_sub hI2)).const_mul (a ^ 2 + b ^ 2)⁻¹).congr_deriv ?_
    simp only [show (1 : ℝ) = ↑(1 : ℤ) by norm_num, show (2 : ℝ) = ↑(2 : ℤ) by norm_num, hp, PowerExtension.real, zpow_one, zpow_ofNat]
    generalize Real.tan (c + d * x) = t at hz ⊢
    field_simp [hd, hn, hs, hz]
    ring


end RealTangentPowerRecurrence

/-- Restore the term coming from the nonzero real quadratic constant. -/
def rubi04_03_01_01Rule008PowerOfLinearInTanReductionRealQuadratic : CalculusRule :=
  { RealTangentPowerRecurrence.chart rubi04_03_01_01Rule008PowerOfLinearInTanReduction false with
    id := "integration.rubi04_03_01_01Rule008PowerOfLinearInTanReductionRealQuadratic" }

def rubi04_03_01_01Rule008PowerOfLinearInTanReductionRealQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_01Rule008PowerOfLinearInTanReductionRealQuadratic_holds_real :
    rubi04_03_01_01Rule008PowerOfLinearInTanReductionRealQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_01Rule008PowerOfLinearInTanReductionRealQuadratic.heads .real := .of_off_all_cuts_real <|
  ⟨by simp [rubi04_03_01_01Rule008PowerOfLinearInTanReductionRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealTangentPowerRecurrence.chart_holds E rubi04_03_01_01Rule008PowerOfLinearInTanReduction false⟩

/-- With `a=b=d=1` and `c=x=0`, the integrand has derivative `3`. -/
private theorem tangent_power_instance_8 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_01Rule008PowerOfLinearInTanReductionRealQuadratic
    let s : String → ℝ := fun v => if v = "c" ∨ v = "x" then 0 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_01Rule008PowerOfLinearInTanReductionRealQuadratic]
  read_power_recurrence
  norm_num [RealPowerIsDefined]

/-- Restore the term coming from the nonzero real quadratic constant. -/
def rubi04_03_01_01Rule009PowerOfLinearInTanReductionRealQuadratic : CalculusRule :=
  { RealTangentPowerRecurrence.chart rubi04_03_01_01Rule009PowerOfLinearInTanReduction true with
    id := "integration.rubi04_03_01_01Rule009PowerOfLinearInTanReductionRealQuadratic" }

def rubi04_03_01_01Rule009PowerOfLinearInTanReductionRealQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_01Rule009PowerOfLinearInTanReductionRealQuadratic_holds_real :
    rubi04_03_01_01Rule009PowerOfLinearInTanReductionRealQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_01Rule009PowerOfLinearInTanReductionRealQuadratic.heads .real := .of_off_all_cuts_real <|
  ⟨by simp [rubi04_03_01_01Rule009PowerOfLinearInTanReductionRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealTangentPowerRecurrence.chart_holds E rubi04_03_01_01Rule009PowerOfLinearInTanReduction true⟩

/-- With `a=b=d=1` and `c=x=0`, the integrand has derivative `2`. -/
private theorem tangent_power_instance_9 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_01Rule009PowerOfLinearInTanReductionRealQuadratic
    let s : String → ℝ := fun v => if v = "c" ∨ v = "x" then 0 else if v = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_01Rule009PowerOfLinearInTanReductionRealQuadratic]
  read_power_recurrence
  norm_num [RealPowerIsDefined]

end OSR.Rubi
