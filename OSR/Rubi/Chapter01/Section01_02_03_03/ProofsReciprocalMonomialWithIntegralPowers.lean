module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Reverse the inner monomial under integral split powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Reversing the inner monomial keeps the exponent relations and the integral split powers. -/
def rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents : CalculusRule :=
  { rubi01_02_03_03Rule002TwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:4"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.var "p"),
      .int (.var "q")] }

private theorem rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents.conditions rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents.body rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents.result rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents, rubi01_02_03_03Rule002TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1 + k2) = P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) (L.pow_ne H7) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := n * (2 * (k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2) (2 * k1 + k2) 0 H7 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H7)
  have hn3 : e + d * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x n)⁻¹ = ((P.pow x n
        * e + d)) / (P.pow x n) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz2 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn3)
      (by ring) (by
      rw [show e + d * (P.pow x n)⁻¹ = (P.pow x n * e + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  have hn4 : c + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2
        * c + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ (L.pow_ne H7))
  have hz3 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show c + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + a)
          * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp7.1⟩, hp4.1, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H7))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k2 = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (X1 * e + d) ^ k2 = X4 at *
  generalize (X1 ^ 2 * c + a) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents_holds_real : rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents_holds_complex : rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "mn" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule002TwoBinomialPowersRewriting.conditions := by
  norm_num [rubi01_02_03_03Rule002TwoBinomialPowersRewritingWithCompatibleExponents, rubi01_02_03_03Rule002TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]
  all_goals exact ⟨1, by norm_num⟩

/-- Reversing the inner monomial keeps the exponent relations and the integral split powers. -/
def rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents : CalculusRule :=
  { rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:39"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .int (.var "q")] }

private theorem rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents.conditions rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents.body rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents.result rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents, rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a, env "b" = b,
      env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n * (k1 : 𝕜)) (r := P.pow x (-1 * n) ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H12 ⊢
  have hn1 : P.pow x (-1 * n)
      * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x (-1 * n)) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n)
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show d + e * P.pow x (-1 * n) = (P.pow x (-1 * n) * e + d) by ring, ])
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H8)
  have hn2 : e + d * (P.pow x (-1 * n))⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x (-1 * n))⁻¹ = ((P.pow x (-1 * n) * e + d)) / (P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x (-1 * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1
      * n) * e + d) ^ k1 * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) * e + d) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp3.1, hp1.1, hp5.1⟩, ⟨hp1.1, hp2.1⟩, H12⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  generalize P.pow x (-1 * n) = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X1 ^ 2)⁻¹) p = X3 at *
  generalize (X1 * e + d) ^ k1 = X4 at *
  field_simp

theorem rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents_holds_real : rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents_holds_complex : rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents_holds_of_laws InterpretationLaws.complex

example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "mn" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.conditions := by
  norm_num [rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewritingWithCompatibleExponents, rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
