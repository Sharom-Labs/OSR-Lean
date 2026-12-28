module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.app2 _ (.var rfl)
    (.pow_eq_sq_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution .real :=
  rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_02Version4_16Rule006XPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution.x rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution.conditions rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution.body rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution.result
      rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution.integrals rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine_pow K "v0" "v1" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 1) rfl))
    fun env hc hb v => .mul_right (.var_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 1) rfl))) (.pow
    (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide))))
    (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by
    decide) rfl (by simp [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution.x = "x" from rfl])) (by
    decide)))) (.var rfl) (by decide))

theorem rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution .real :=
  rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

/-- An affine coordinate change needs only the integral monomial order and nonzero slope. -/
def rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitution with
    id := "integration.rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:29"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.var "m"),
      .ne (.var "v1") (.int 0)] }

private theorem rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (_A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope.x rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope.conditions rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope.body rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope.result
      rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope.integrals rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine_pow K "v0" "v1" "m" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 2) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 1) rfl))
    fun env hc hb v => .mul_right (.var_pow_of_affine_substitution K hb (hc _ (List.mem_of_getElem? (i := 1) rfl))) (.pow
    (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide))))
    (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by
    decide) rfl (by simp [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope.x = "x" from rfl])) (by
    decide)))) (.var rfl) (by decide))

theorem rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope .real :=
  rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_02Rule041XPowerTimesPowerOfTrinomialInLinearSubstitutionWithNonzeroSlope_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 2) rfl))).1)
    fun env hc v hv => .mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2)
    rfl))) trivial rfl))) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_eq_two_mul (K.int_over_succ (hc
    _ (List.mem_of_getElem? (i := 2) rfl))) (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial,
    trivial⟩ (K.evalWithPowers_two_mul_parameter (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution .real :=
  rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_02Rule032XPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting.body rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting.result rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n,
      env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n * (k1 : 𝕜)) (r := P.pow x m * P.pow x (-1
      * n) ^ k1) 1 k1 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H9 ⊢
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H7)
  have hn1 : P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c) * (1 / P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X2 at *; field_simp; ring), h, zero_mul])
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x (-1 * n) + c * (P.pow x (-1
      * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n) * a + c) ^ k1
      * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
          * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X2 at *; field_simp; ring), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = ((P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c)) / (P.pow x (-1
        * n) ^ 2) by (generalize P.pow x (-1 * n) = X2 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H7))
  have hz2 : P.pow x (-1 * n) ^ (-(2 * k1)) = ((P.pow x (-1
      * n) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1
      * n) ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c) ^ k1 * ((P.pow x (-1 * n) ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = (P.pow x (-1
          * n) ^ 2 * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-2 : ℤ) by (generalize P.pow x (-1 * n) = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp2.1, ⟨hp1.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  generalize P.pow x m = X1 at *
  generalize P.pow x (-1 * n) = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize (X2 ^ 2 * b + X2 * a + c) ^ k1 = X4 at *
  field_simp

theorem rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

/-- The monomial may have any order; only the outer power must split. -/
def rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower : CalculusRule :=
  { rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:26"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")), .int (.var "p")] }

private theorem rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower.conditions rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower.body rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower.result rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower, rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n,
      env "p" = p at *
  obtain ⟨rfl, ⟨k, rfl⟩⟩ := hc
  obtain ⟨hm, ⟨hNeg, hPos⟩, hA⟩ := hF
  have hInv := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 hPos rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_one, zpow_zero, mul_one])
  have hSq := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 hPos rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, zpow_zero, pow_zero, mul_one])
  have hShift := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n * (k : 𝕜))
    (r := P.pow x m * (P.pow x n ^ k)⁻¹) 1 (-k) 0 hm hPos rfl (by push_cast; ring)
    (by simp only [zpow_neg, zpow_one, zpow_zero, mul_one])
  simp only [hInv.2, hSq.2, hShift.2] at hA ⊢
  have hA0 := L.pow.ne_zero _ _ hA
  have hT := L.alg.ne_zero _ _ hPos
  generalize P.pow x n = T at *
  have hRel : b + a * T + c * T ^ 2 = T * (a + b * T⁻¹ + c * T) := by
    field_simp; ring
  refine ⟨⟨hShift.1, ⟨hPos, hSq.1⟩, L.pow.int_defined _ k (hRel ▸ mul_ne_zero hT hA0)⟩, ?_⟩
  rw [hRel, L.pow.pow_int, L.pow.pow_int, mul_zpow]
  field_simp [zpow_ne_zero k hT]

theorem rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower_holds_real :
    rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower_holds_complex :
    rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_02_03_02Rule037XPowerTimesPowerOfXPowerSumRewritingWithIntegralOuterPower_holds_of_laws InterpretationLaws.complex)

/-- RUBI 1.2.3.2 #39, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202727
  description := "RUBI 1.2.3.2 #39"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:39" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#39"

theorem rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate.body rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate.result rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, Hg1⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H11 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨H8, ⟨(L.rootDefined_of_nonneg _ Hg1), H9⟩, hn4⟩, H8, ⟨(L.rootDefined_of_nonneg _ Hg1), H9⟩, hn6⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩,
      (L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X2 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate_holds_real : rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate_holds_complex : rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_02Rule034XPowerOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction.conditions rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction.body rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction.result rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hz1 : (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ (k1 - 1) = (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n
      * b + a)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1 + -1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : a * d * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * d * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * d * n
        * (k1 : 𝕜) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2))
        (H6)) (hn2)) (hn3)
  have hn5 : a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * n * (k1 : 𝕜) * (4
        * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)) (hn2)) (hn3)
  refine ⟨⟨⟨H9, ⟨H10, hp1.1⟩, hp7.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, H10⟩, ⟨H10, hp1.1⟩, hp7.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn6 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : (k1 : 𝕜) - 1 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k1 = X3 at *
  generalize eD1 : X2 ^ 2 * c + X2 * b + a = D1 at *
  generalize eD2 : (k1 : 𝕜) - 1 + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction_holds_real : rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction_holds_complex : rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_02Rule035XPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
