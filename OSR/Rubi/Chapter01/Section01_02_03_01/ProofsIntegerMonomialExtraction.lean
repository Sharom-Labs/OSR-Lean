module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedRules001To010AndVersion4_16Rules001To008
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReciprocalSubstitution
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.Algebraic
import OSR.Toolkit.HalfPower
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Extracting a monomial at integral outer orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Extract the monomial without imposing a direction or requiring unused coefficients to be nonzero. -/
def rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder : CalculusRule :=
  { rubi01_02_03_01Rule010PowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p.m:10"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .int (.var "p")] }

private theorem rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder.conditions rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder.body rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder.result rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder, rubi01_02_03_01Rule010PowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H5) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ k1)⁻¹) (-k1) 0 H5 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H7 ⊢
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H5)
  have hn1 : P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c) * (1 / P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), h, zero_mul])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x (-1 * n) + c * (P.pow x (-1
      * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n) * a + c) ^ k1
      * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
          * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp; ring), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = ((P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c)) / (P.pow x (-1
        * n) ^ 2) by (generalize P.pow x (-1 * n) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H5))
  have hz2 : P.pow x (-1 * n) ^ (-(2 * k1)) = ((P.pow x (-1
      * n) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H5) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1
      * n) ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c) ^ k1 * ((P.pow x (-1 * n) ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = (P.pow x (-1
          * n) ^ 2 * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-2 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp5.1⟩, hp3.1, inv_ne_zero ((zpow_ne_zero k1 (L.pow_ne H5)))⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H5))
  generalize P.pow x (-1 * n) = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * b + X1 * a + c) ^ k1 = X3 at *
  field_simp

theorem rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder_holds_real :
    rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder.HoldsForAllExponents .real :=
  rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder_holds_complex :
    rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder_holds_of_laws InterpretationLaws.complex

/-- Extract the monomial without imposing a direction or requiring unused coefficients to be nonzero. -/
def rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewritingWithIntegralOrder : CalculusRule :=
  { rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewritingWithIntegralOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:8"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .int (.var "p")] }

theorem rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewritingWithIntegralOrder_holds_real :
    rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewritingWithIntegralOrder.HoldsForAllExponents .real :=
  rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewritingWithIntegralOrder_holds_complex :
    rubi01_02_03_01Version4_16Rule008PowerOfXPowerSumRewritingWithIntegralOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi01_02_03_01Rule010PowerOfXPowerSumRewritingWithIntegralOrder_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
