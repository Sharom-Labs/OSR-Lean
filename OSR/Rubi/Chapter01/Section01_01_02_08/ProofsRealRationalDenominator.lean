module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section

/-! # Rationalize the denominator of a real quadratic power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter
open scoped Topology

local notation "original" => rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting

namespace RealRationalDenominator3

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def x := Expr.var "x"
def linear := add (.var "c") (mul (.var "d") x)
def quadratic := add (.var "a") (mul (.var "b") (.pow x (.int 2)))
def inv (u : Expr) := Expr.pow u (.int (-1))
def quarter (n : Int) := mul (.int n) (inv (.int 4))
def num : Expr := x

def rule : CalculusRule :=
  { original with
    id := "integration.rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewritingRealRationalDenominator"
    result := .var "I1"
    integrals := [("I1", mul (mul num (.pow quadratic (quarter 1))) (inv (mul linear quadratic)))]
    offCutComplex := []
    description := "Move the complementary power of the quadratic to the numerator"
    conditions := [] }

private theorem negative_one (u : ℝ) : RealPowerIsDefined u (-1) ↔ u ≠ 0 :=
  ⟨RealPowerIsDefined.ne_zero, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem not_int (k : ℤ) (hk : (3 / 4 : ℝ) = k) : False := by
  have k0 : 0 < k := by exact_mod_cast (hk ▸ (by norm_num : 0 < (3 / 4 : ℝ)))
  have k1 : k < 1 := by exact_mod_cast (hk ▸ (by norm_num : (3 / 4 : ℝ) < 1))
  omega

private theorem power_pos (u : ℝ) : RealPowerIsDefined u (3 / 4) → 0 < u := by
  rintro (h | ⟨_, k, hk⟩)
  · exact h
  · exact (not_int k hk).elim

private theorem arithmetic {l q w : ℝ} (hq : 0 < q) (hl : l ≠ 0) :
    w * q ^ (1 / 4 : ℝ) * (l*q)⁻¹ = w * (l * q ^ (3 / 4 : ℝ))⁻¹ := by
  have hp := (Real.rpow_pos_of_pos hq (3 / 4 : ℝ)).ne'
  have he : (1 / 4 : ℝ) + 3 / 4 = 1 := by norm_num
  have hh : q ^ (1 / 4 : ℝ) * q ^ (3 / 4 : ℝ) = q := by
    rw [← Real.rpow_add hq, he, Real.rpow_one]
  field_simp
  rw [mul_assoc, hh]

open Lean.Parser.Tactic in
macro "read_real_quarter_3" loc:(location)? : tactic =>
  `(tactic| simp [rule, rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting, mul, add, x, linear, quadratic, num, quarter, inv, assignmentWithIntegralValues,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_neg_one, Real.rpow_two, intValue_real_two,
    negative_one, -mul_inv_rev, -mul_eq_zero] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) :
    rule.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) rule.body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, rule, rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewriting]
  intro env _ t hF
  read_real_quarter_3 at hF ⊢
  simp only [show (4 : ℝ)⁻¹ = 1/4 by norm_num, show (3 : ℝ) * (1/4) = 3/4 by norm_num] at hF ⊢
  have hq := hF.1.mono fun _ h => power_pos _ (h.elim
    (fun ⟨k, hk, _⟩ => (not_int k ((FieldInterpretation.real.toInt?_eq _ _).1 hk)).elim) id)
  have hp := (hq.and hF.2).mono fun _ ⟨h, nz⟩ =>
    And.intro (Or.inl h : RealPowerIsDefined _ (1 / 4)) (mul_ne_zero (left_ne_zero_of_mul nz) h.ne')
  refine ⟨⟨hp.mono (fun _ h => Or.inr h.1), hp.mono (fun _ h => h.2)⟩, fun _ hI => ?_⟩
  exact hI.congr_deriv (arithmetic hq.self_of_nhds (left_ne_zero_of_mul hF.2.self_of_nhds))

end RealRationalDenominator3

/-- Keep the radical real and leave a rational denominator for further reduction. -/
def rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewritingRealRationalDenominator : CalculusRule := RealRationalDenominator3.rule

def rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewritingRealRationalDenominator.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewritingRealRationalDenominator_holds_real :
    rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewritingRealRationalDenominator.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewritingRealRationalDenominator.heads .real :=
  ⟨by simp [rubi01_01_02_08Rule086XOverProductOfLinearAndQuadraticBinomialToThreeFourthsRewritingRealRationalDenominator.heads, AllHeadsHaveMeaning], fun E _ => RealRationalDenominator3.holds E⟩

/-- The original conditions admit a=-1, b=2, c=d=1. At x=1 the integrand is not constant. -/
private theorem real_quarter_instance : HasDerivAt
    (fun t : ℝ => t * ((1+t) * (-1+2*t^2) ^ (3/4 : ℝ))⁻¹) (-5/4) 1 := by
  have d := hasDerivAt_id (1 : ℝ)
  have l := d.const_add 1
  have q := ((d.pow 2).const_mul 2).const_add (-1)
  have p := q.rpow_const (p := (3/4 : ℝ)) (by norm_num)
  have h := (l.mul p).inv (by norm_num)
  have h := d.mul h
  convert h using 1 <;> first | rfl | norm_num

end OSR.Rubi
