module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules033To059
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.RealRootSigns
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

/-! # A real hyperbolic phase for the weighted nested quartic radical -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

local notation "original" => rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion

namespace RealQuarticHyperbolicPhase

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def div := Expr.app2 .div
def sqrt (u : Expr) := Expr.app2 .root u (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def e := Expr.var "e"
def x := Expr.var "x"
def y := mul b (.pow x (.int 2))
def scale := sqrt a
def phase := Expr.app1 .arcsinh (div y scale)
def weight := Expr.pow (add (.var "c") (mul (.var "d") x)) (.var "m")
def inner := div (mul weight (.app1 .exp (div phase (.int 2)))) (.app1 .cosh phase)

def rule : CalculusRule :=
  { original with
    id := "integration.rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansionRealHyperbolicPhase"
    result := div (.var "I1") (sqrt scale)
    integrals := [("I1", inner)]
    description := "Replace the nested quartic radical by a single real hyperbolic phase"
    conditions := [.eq e (.pow b (.int 2)), .gt a (.int 0)] }

private theorem phase_identity (a y w : ℝ) (ha : 0 < a) :
    let A := √a
    let z := Real.arsinh (y/A)
    let R := √(a+y^2)
    (w * Real.exp (z/2) / Real.cosh z) / √A = w * √(y + R) * R⁻¹ := by
  intro A z R
  have hA : 0 < A := Real.sqrt_pos.2 ha
  have haa : A^2 = a := Real.sq_sqrt ha.le
  have hcosh : 0 < Real.cosh z := Real.cosh_pos _
  have hsin : A * Real.sinh z = y := by
    dsimp only [z]
    rw [Real.sinh_arsinh]
    field_simp
  have hR : R = A * Real.cosh z := by
    have hp : 0 ≤ A * Real.cosh z := (mul_pos hA hcosh).le
    apply (pow_left_inj₀ (Real.sqrt_nonneg _) hp (by decide : 2 ≠ 0)).1
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.cosh_sq]
    rw [← haa, ← hsin]
    ring
  have hyR : y + R = A * Real.exp z := by
    rw [hR, ← hsin, Real.cosh_eq, Real.sinh_eq]
    ring
  have hExp : √(Real.exp z) = Real.exp (z/2) := by
    calc
      √(Real.exp z) = √(Real.exp (z/2) ^ 2) := by rw [pow_two, ← Real.exp_add]; ring_nf
      _ = Real.exp (z/2) := Real.sqrt_sq (Real.exp_pos _).le
  rw [hyR, Real.sqrt_mul hA.le, hExp, hR]
  have ha' := (Real.sqrt_pos.2 hA).ne'
  have hs := Real.sq_sqrt hA.le
  field_simp
  rw [hs]

open Lean.Parser.Tactic in
macro "read_quartic_phase" loc:(location)? : tactic =>
  `(tactic| simp [rule, rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion,
    inner, phase, weight, scale, y, x, a, b, e, sqrt, RealQuarticHyperbolicPhase.mul, add, div,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.withHeadInterpretation, real_root_two, real_root_defined_two, FieldInterpretation.real, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, intValue_real_two, Real.rpow_neg_one] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) :
    rule.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) rule.body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rule,
    rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansion]
  intro env hc t hF
  read_quartic_phase at hc hF ⊢
  obtain ⟨he, ha⟩ := hc
  have hp : 0 < √(env "a") := Real.sqrt_pos.2 ha
  refine ⟨?_, fun Φ hI => ⟨?_, ?_⟩⟩
  · exact ⟨⟨hF.1.1, ha.le, hp.ne'⟩, ⟨ha.le, hp.ne'⟩,
      .of_forall (fun _ => (Real.sqrt_pos.2 (by positivity)).ne')⟩
  · exact ⟨ha.le, hp.ne'⟩
  · have d := hI.div_const (√(√(env "a")))
    refine d.congr_deriv ?_
    rw [he]
    have h : env "b" ^ 2 * t ^ 4 = (env "b" * t ^ 2)^2 := by ring
    rw [h]
    simpa only [Real.cosh_arsinh, add_comm 1] using phase_identity _ _ _ ha

end RealQuarticHyperbolicPhase

/-- Remove the nested variable radicals using one real arsinh phase. -/
def rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansionRealHyperbolicPhase : CalculusRule :=
  RealQuarticHyperbolicPhase.rule

def rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansionRealHyperbolicPhase.heads : List HeadSemantics := []

theorem rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansionRealHyperbolicPhase_holds_real :
    rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansionRealHyperbolicPhase.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansionRealHyperbolicPhase.heads .real :=
  ⟨by simp [rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansionRealHyperbolicPhase.heads,
    AllHeadsHaveMeaning], fun E _ => RealQuarticHyperbolicPhase.holds E⟩

/-- All constants one: the original integrand has derivative one at zero. -/
private theorem quartic_hyperbolic_instance : HasDerivAt
    (fun t : ℝ => (1+t) * √(t^2 + √(1+t^4)) * (√(1+t^4))⁻¹) 1 0 := by
  have d := hasDerivAt_id (0 : ℝ)
  have R := ((d.pow 4).const_add 1).sqrt (by norm_num)
  have Z := ((d.pow 2).add R).sqrt (by norm_num)
  have h := ((d.const_add 1).mul Z).mul (R.inv (by norm_num))
  convert h using 1 <;> first | rfl | norm_num

end OSR.Rubi
