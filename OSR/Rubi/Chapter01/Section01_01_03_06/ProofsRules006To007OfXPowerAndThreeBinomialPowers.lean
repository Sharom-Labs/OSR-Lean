module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.x rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.conditions rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.body rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.result
      rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.integrals rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _
    (List.mem_of_getElem? (i := 0) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution .real :=
  rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.conditions rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.body rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.result rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : P.pow x n ^ (k1 + k2 + k3) = P.pow x n ^ k1 * P.pow x n ^ k2 * P.pow x n ^ k3 := by
    rw [show k1 + k2 + k3 = k1 + k2 + k3 by ring, zpow_add₀ (L.pow_ne H12),
        zpow_add₀ (L.pow_ne H12)]
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n * ((k1 : 𝕜) + (k2 : 𝕜) + (k3 : 𝕜))) (r := P.pow x m
      * (P.pow x n ^ k1 * P.pow x n ^ k2 * P.pow x n ^ k3)) 1 (k1 + k2 + k3) 0 H11 H12
      rfl (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hn2 : P.pow x n * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k2) k2 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show c + d * P.pow x n = (P.pow x n * d + c) by ring, ])
  have hn3 : P.pow x n * f + e ≠ 0 := fun h => (L.pow.ne_zero _ _ H17) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := e + f * P.pow x n) (e := (k3 : 𝕜)) (r := (P.pow x n
      * f + e) ^ k3) k3 (L.pow.ne_zero _ _ H17)
      (by ring) (by
      rw [show e + f * P.pow x n = (P.pow x n * f + e) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H12)
  have hn4 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n
        * b + a)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H12))
  have hz2 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k1 = -k1 by ring, hz2])
  have hn5 : d + c * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show d + c * (P.pow x n)⁻¹ = ((P.pow x n
        * d + c)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn2) ((L.pow_ne H12))
  have hz3 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := d + c * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn5)
      (by ring) (by
      rw [show d + c * (P.pow x n)⁻¹ = (P.pow x n * d + c)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn6 : f + e * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show f + e * (P.pow x n)⁻¹ = ((P.pow x n
        * f + e)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn3) ((L.pow_ne H12))
  have hz4 : P.pow x n ^ (-k3) = (P.pow x n ^ k3)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := f + e * (P.pow x n)⁻¹) (e := (k3 : 𝕜)) (r := (P.pow x n
      * f + e) ^ k3 * (P.pow x n ^ k3)⁻¹) k3 (hn6)
      (by ring) (by
      rw [show f + e * (P.pow x n)⁻¹ = (P.pow x n * f + e)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k3 = -k3 by ring, hz4])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨⟨hp2.1, hp1.1, hp6.1⟩, hp1.1, hp7.1⟩, hp1.1, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H12))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H12))
  have hx4 : P.pow x n ^ k3 ≠ 0 := (zpow_ne_zero k3 (L.pow_ne H12))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize X2 ^ k2 = X4 at *
  generalize X2 ^ k3 = X5 at *
  generalize (X2 * b + a) ^ k1 = X6 at *
  generalize (X2 * d + c) ^ k2 = X7 at *
  generalize (X2 * f + e) ^ k3 = X8 at *
  field_simp

theorem rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_real : rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_complex : rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
