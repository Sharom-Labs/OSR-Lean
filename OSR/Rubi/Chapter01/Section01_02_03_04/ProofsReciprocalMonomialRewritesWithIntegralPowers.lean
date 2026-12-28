module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules001To022OfXPowerTimesPowersOfBinomialAndTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Reciprocal monomial rewrites with integral powers -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The formula at the written exponent balance. -/
def rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers : CalculusRule :=
  { rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:9"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "p"),
    .int (.var "q")] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers.conditions OSR.Rubi.rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers.body OSR.Rubi.rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers.result OSR.Rubi.rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers, OSR.Rubi.rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1 + k2) = P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) (L.pow_ne H10) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n * (2 * (k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x m
      * (P.pow x n ^ k2 * (P.pow x n ^ k1) ^ 2)) 1 (2 * k1 + k2) 0 H9 H10
      rfl (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H14 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H14) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H10)
  have hn3 : e + d * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x n)⁻¹ = ((P.pow x n
        * e + d)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz2 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn3)
      (by ring) (by
      rw [show e + d * (P.pow x n)⁻¹ = (P.pow x n * e + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  have hn4 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n
        * b + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ (L.pow_ne H10))
  have hz3 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H10) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c + b * (P.pow x n)⁻¹ + a
      * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp),
          mul_zpow, ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp7.1⟩, ⟨hp3.1, hp4.1⟩, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize X2 ^ k1 = X4 at *
  generalize (X2 * e + d) ^ k2 = X5 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k1 = X6 at *
  field_simp

theorem rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers_holds_real : OSR.Rubi.rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers.HoldsForAllExponents .real := rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers_holds_complex : OSR.Rubi.rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions := by
  norm_num [rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewritingWithIntegralPowers, rubi01_02_03_04Rule009XPowerTimesBinomialPowerTimesTrinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  exact ⟨1, by norm_num⟩

/-- The formula at the written exponent balance. -/
def rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers : CalculusRule :=
  { rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:10"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "p"),
    .int (.var "q")] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers.conditions OSR.Rubi.rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers.body OSR.Rubi.rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers.result OSR.Rubi.rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers, OSR.Rubi.rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewriting] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1 + k2) = P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) (L.pow_ne H9) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n * (2 * (k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x m
      * (P.pow x n ^ k2 * (P.pow x n ^ k1) ^ 2)) 1 (2 * k1 + k2) 0 H8 H9
      rfl (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H12 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hn3 : e + d * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x n)⁻¹ = ((P.pow x n
        * e + d)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H9))
  have hz2 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn3)
      (by ring) (by
      rw [show e + d * (P.pow x n)⁻¹ = (P.pow x n * e + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  have hn4 : c + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2
        * c + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ (L.pow_ne H9))
  have hz3 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H9) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show c + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + a)
          * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp7.1⟩, hp4.1, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H9))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H9))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k2 = X3 at *
  generalize X2 ^ k1 = X4 at *
  generalize (X2 * e + d) ^ k2 = X5 at *
  generalize (X2 ^ 2 * c + a) ^ k1 = X6 at *
  field_simp

theorem rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers_holds_real : OSR.Rubi.rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers.HoldsForAllExponents .real := rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers_holds_complex : OSR.Rubi.rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers_holds_of_laws InterpretationLaws.complex

end

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewriting.conditions := by
  norm_num [rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewritingWithIntegralPowers, rubi01_02_03_04Rule010XPowerTimesTwoBinomialPowersRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
