module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
public import OSR.Toolkit.RealRootSigns
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

/-! # Combine the three real radicals without reversing the sign of the first base -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

namespace RealCombinedLinearRadicals

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def x := Expr.var "x"
def linear (c d : String) := add (.var c) (mul (.var d) x)
def sqrt (A : Expr) := Expr.app2 .root A (.int 2)
def inv (A : Expr) := Expr.pow A (.int (-1))
def integrand := sqrt (mul (linear "e" "f") (inv (mul (mul (.var "b") x) (linear "c" "d"))))
def chart (r : CalculusRule) : CalculusRule :=
  { r with
    result := .var "I1"
    integrals := [("I1", integrand)]
    offCutComplex := []
    description := "Combine the quotient of real square roots into a single square root"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

open Lean.Parser.Tactic in
macro "read_combined_radicals" loc:(location)? : tactic =>
  `(tactic| simp [chart, integrand, sqrt, inv, linear, x, RealCombinedLinearRadicals.mul, add,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.withHeadInterpretation, real_root_two, real_root_defined_two,
    intValue_real_two, pow_defined_iff_real, realWithHeads_pow, Real.rpow_neg_one,
    negative_one, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

private theorem arithmetic {B C E : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hB : √B ≠ 0) (hC : √C ≠ 0) :
    ((B ≠ 0 ∧ C ≠ 0) ∧ 0 ≤ E * (B*C)⁻¹) ∧
      √(E * (B*C)⁻¹) = √E * (√B * √C)⁻¹ := by
  have bp := (Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg B) (Ne.symm hB))).ne'
  have cp := (Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg C) (Ne.symm hC))).ne'
  refine ⟨⟨⟨bp, cp⟩, mul_nonneg he (inv_nonneg.2 (mul_nonneg hb hc))⟩, ?_⟩
  rw [← div_eq_mul_inv, Real.sqrt_div he, Real.sqrt_mul hb, div_eq_mul_inv]

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (hs : r.shape = .antiderivRec)
    (hx : r.x = "x")
    (hbody : r.body = mul (sqrt (linear "e" "f")) (inv (mul (sqrt (mul (.var "b") x)) (sqrt (linear "c" "d"))))) :
    (chart r).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx, hbody]
  intro env _ t hF
  read_combined_radicals at hF ⊢
  obtain ⟨he, ⟨hb, hc⟩, hn⟩ := hF
  have facts := (he.and (hb.and (hc.and hn))).mono fun _ ⟨e, b, c, n⟩ =>
    arithmetic b c e (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)
  refine ⟨⟨facts.mono (fun _ h => mul_ne_zero h.1.1.1 h.1.1.2), facts.mono (fun _ h => h.1.2)⟩, ?_⟩
  exact fun _ hI => hI.congr_deriv facts.self_of_nhds.2

end RealCombinedLinearRadicals

/-- Combine the three radicals without introducing the undefined square root of `−b*x`. -/
def rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals : CalculusRule :=
  { RealCombinedLinearRadicals.chart rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting with id := "integration.rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals" }

def rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals_holds_real :
    rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals.heads .real :=
  ⟨by simp [rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals.heads, AllHeadsHaveMeaning],
    fun E _ => RealCombinedLinearRadicals.holds E rubi01_01_01_03Rule040SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting rfl rfl rfl⟩

/-- Combine the three radicals without introducing the undefined square root of `−b*x`. -/
def rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals : CalculusRule :=
  { RealCombinedLinearRadicals.chart rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting with id := "integration.rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals" }

def rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals_holds_real :
    rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals.heads .real :=
  ⟨by simp [rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewritingRealCombinedRadicals.heads, AllHeadsHaveMeaning],
    fun E _ => RealCombinedLinearRadicals.holds E rubi01_01_01_03Version4_16Rule037SqrtLinearOverProductOfSqrtXAndSqrtLinearRewriting rfl rfl rfl⟩

/-- Both editions have the same input: taking b=c=e=1 and d=f=0 gives x⁻¹ᐟ² near x=1. -/
private theorem combined_radicals_instance : HasDerivAt (fun t : ℝ => (√t)⁻¹) (-1 / 2) 1 := by
  have d := ((hasDerivAt_id (1 : ℝ)).sqrt (by norm_num)).inv (by simp)
  convert d using 1 <;> first | rfl | norm_num

end OSR.Rubi
