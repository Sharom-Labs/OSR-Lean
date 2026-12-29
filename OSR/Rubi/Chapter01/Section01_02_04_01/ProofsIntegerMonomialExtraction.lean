module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_01.StatedRules002To010AndVersion4_16Rule001
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Extracting a monomial at integral outer orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Extract the monomial without imposing a direction or requiring unused coefficients to be nonzero. -/
def rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder : CalculusRule :=
  { rubi01_02_04_01Rule002PowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.1 (a x^q+b x^n+c x^(2 n-q))^p:2"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
      .int (.var "p")] }

private theorem rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder.conditions rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder.body rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder.result rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder, rubi01_02_04_01Rule002PowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) * q) (r := P.pow x q ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H9 H8
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) 1 (-1) 0 H10 H8
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1 * q) = (P.pow x (2
          * n + -1 * q) * c + P.pow x n * b + P.pow x q * a) by ring, ])
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H8)
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
        * (P.pow x q)⁻¹) = ((P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
        * a)) / (P.pow x q) by (generalize P.pow x (2 * n + -1 * q) = X3 at *; generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n
      * b + P.pow x q * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
          * (P.pow x q)⁻¹) = (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x (2 * n + -1 * q) = X3 at *; generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (2 * n + -1 * q) = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize (X3 * c + X2 * b + X1 * a) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder_holds_real :
    rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder.HoldsForAllExponents .real :=
  rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder_holds_complex :
    rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder_holds_of_laws InterpretationLaws.complex

/-- The original direction selector excludes equal monomial orders. -/
example :
    let env : String → ℝ := fun k => if k = "q" ∨ k = "n" ∨ k = "r" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder.conditions ∧
      ¬ AllConditionsHold .real .real env rubi01_02_04_01Rule002PowerOfXPowerSumRewriting.conditions := by
  norm_num [rubi01_02_04_01Rule002PowerOfXPowerSumRewritingWithIntegralOrder,
    rubi01_02_04_01Rule002PowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, FieldInterpretation.real, Expr.closed]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
