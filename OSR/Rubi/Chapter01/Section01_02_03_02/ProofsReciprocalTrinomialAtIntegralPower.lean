module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Reversing the monomial in a trinomial at integral outer power -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The formula without the original selection tests. -/
def rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower : CalculusRule :=
  { OSR.Rubi.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:3"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "p")] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower.conditions OSR.Rubi.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower.body OSR.Rubi.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower.result OSR.Rubi.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower, OSR.Rubi.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2
      * k1) = (P.pow x n ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H6) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + 2 * n * (k1 : 𝕜)) (r := P.pow x m
      * (P.pow x n ^ k1) ^ 2) 1 (2 * k1) 0 H5 H6
      rfl (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H8 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hn2 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n
        * b + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H6))
  have hz2 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H6) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c + b * (P.pow x n)⁻¹ + a
      * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp),
          mul_zpow, ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨hp2.1, ⟨hp3.1, hp4.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H6))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k1 = X4 at *
  field_simp

theorem rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower_holds_real : OSR.Rubi.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower.HoldsForAllExponents .real := rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower_holds_complex : OSR.Rubi.rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower_holds_of_laws InterpretationLaws.complex

end

open OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewriting.conditions := by
  norm_num [rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewritingWithIntegralPower, rubi01_02_03_02Rule007XPowerTimesTrinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
