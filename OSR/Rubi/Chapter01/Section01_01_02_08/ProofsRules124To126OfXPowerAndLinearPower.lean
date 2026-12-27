module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules107To126WithSqrtOfQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #188: rewriting as the same integral. -/
theorem rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule126XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, ⟨k2, hi2⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : n = (k2 : 𝕜) - 1 / 2 := by linear_combination hi2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k2 H9 (by ring)
  have hz1 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d * x)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k2 * (c + d * x)⁻¹)) (k2 - 1) H9
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H10 (by ring)
  have hz2 : (a + b * x ^ 2) ^ (k1 - 1) = (a + b * x ^ 2) ^ k1 * (a + b
      * x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (a + b * x ^ 2) ^ (k1 - 1) = (a + b * x ^ 2) ^ k1 * (a + b * x ^ 2)⁻¹ := hz2
  have hp3 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b
      * x ^ 2) 2 * ((a + b * x ^ 2) ^ k1 * (a + b * x ^ 2)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb2])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨hp3.1, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))⟩, hp1.1, hp4.1⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx2 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize x ^ k3 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k2 = X3 at *
  generalize I.root (a + b * x ^ 2) 2 = X4 at *
  generalize (a + b * x ^ 2) ^ k1 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule125XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.conditions rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.body rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.result rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.integrals :=
        by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, Ho1, ⟨k2, hi2⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H8 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz2 : c ^ (k1 - 2) = c ^ k1
      * (c ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + -1 * 1 * 2⁻¹) (r := c ^ k1
      * (c ^ 2)⁻¹) (k1 - 2) (H2)
      (by push_cast; ring) (hz2)
  have hp3 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (e * x) ((k2 : 𝕜) / 2)
      * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (e
      * x) ((k2 : 𝕜) / 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := c ^ k1 * c⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz3)
  have hz4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1
      * (c + d * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (H10) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hn4 : (k2 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn5 : a * e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show a * e * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * a * e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H1)) (hn4)
  have hn6 : 2 * a * e * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * a * e * ((k2 : 𝕜) / 2 + 1) = a * e * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (H5) (H1)) (hn4)
  have hn7 := L.ne_zero_of_root_ne_zero H9 H10
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨hp3.1, ⟨hr1, H9⟩, hn1⟩, ⟨⟨⟨⟨hp5.1, hp2.1⟩, hp5.1⟩, hp2.1⟩, hp6.1⟩, hn2⟩, ⟨⟨⟨⟨⟨⟨hp2.1,
      hp3.1⟩, hr1⟩, H9⟩, hn5⟩, hn6⟩, fun _ => (L.pow.ne_zero _ _ H8), fun _ => hn8⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn9 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn4)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize P.pow (e * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize c ^ k1 = X4 at *
  generalize I.root (a + b * x ^ 2) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X5 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(b * x ^ 2) + X5 ^ 2) + b * x ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) / 2 + 1 = D3 at *
  generalize eD4 : -(b * x ^ 2) + X5 ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_real : rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_complex : rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
