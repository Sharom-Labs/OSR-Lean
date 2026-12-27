module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Extracting a monomial from an integer power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower : CalculusRule := { rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting with
  id := "integration.rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:5"
  conditions := [.int (.var "p")] }

theorem rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower.conditions rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower.body rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower.result
        rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower, rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := P.pow x n ^ k1) k1 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H2)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn2 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n * b + a)) / (P.pow x n) by
        (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H1))
  have hz1 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H1) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H1))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 * b + a) ^ k1 = X3 at *
  field_simp

theorem rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower_holds_real : rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower.HoldsForAllExponents .real := rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower_holds_complex : rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
