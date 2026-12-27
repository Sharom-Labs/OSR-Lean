module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReciprocalSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CubeRootCubic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.NonintegerFractions
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #37: raising `4⁻¹` by 1. -/
theorem rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction.conditions
      rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction.body rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction.result
      rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_one_quarter I, Toolkit.not_exists_toInt_five_quarters I, false_or] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 4) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 4) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬P.pow (a + b * x ^ 4) 4⁻¹ = 0 ∨ P.powDefined
    (x * P.pow (a + b * x ^ 4) (4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 4)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_inv
    (by grind)).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 4) (5 * 4⁻¹) = P.pow (a + b * t ^ 4) (4⁻¹) * (a + b * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 4) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 4) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 4 = z1 at *
  have hbba_t : t ≠ 0 := by
    rintro rfl
    simp at hbba0
  field_simp
  subst hz1
  grind

theorem rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_real : rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_complex : rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule055OneOverProductOfXSquaredAndFourthRootOfQuarticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution.x rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution.result
      rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .mul_right_swapped (.variable_pow_of_reciprocal_substitution K A
    R hv) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by decide))⟩

theorem rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution .real :=
  rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule073XPowerTimesBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

theorem rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution.x rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .assoc (.mul_right_swapped
    (.variable_pow_of_reciprocal_substitution K A R hv) (.app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var
    rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by
    decide))))⟩

theorem rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution .real :=
  rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule074XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction.conditions rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction.body rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction.result rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, ⟨H2, k2, hi1⟩, ⟨H3, Ho1⟩, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 := by linear_combination (norm := (field_simp; ring)) (k1 : 𝕜) * hi1
  obtain ⟨H9, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜) + -1 * 1) (r := c ^ k1 * c⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp3 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1
      * (k1 : 𝕜) + 1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp5 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1
      * (k1 : 𝕜) + 1 + -1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz6 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz6)
  have hp7 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1
      * (k1 : 𝕜)) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) * ((c ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2] at H11 ⊢
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2]
  refine ⟨⟨hp7.1, hp1.1, H11⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp1.1, hp8.1⟩, mul_ne_zero (H7) (H1)⟩, hp4.1,
      mul_ne_zero (H7) (H1)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn1 : (k2 : 𝕜) ≠ 0 := fun h => H1 (by linear_combination (k1 : 𝕜) * h)
  generalize P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + (k1 : 𝕜) * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction_holds_real : rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction_holds_complex : rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule058XPowerTimesBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction.conditions rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction.body rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction.result rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, H1, ⟨H2, k2, hi2⟩, ⟨H3, Ho1⟩, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hz : (k1 : 𝕜) ≠ 0 := fun h => ‹¬(k1 : 𝕜) / 2 = 0› (by rw [h, zero_div])
  obtain rfl : m = -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 := by linear_combination (norm := (field_simp; ring)) (k1 : 𝕜) * hi2
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H11)).2 (by linear_combination hq1)
  obtain ⟨⟨H12, H13, H14⟩, H15, H16⟩ := hF
  have hz1 : c ^ (k1 - 1) = c ^ k1
      * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2) + -1 * 1) (r := c ^ k1
      * c⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz1)
  have hz2 : c ^ (1 - k1) = (c ^ k1)⁻¹
      * c := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ (1 - k1) = (c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x) := by
    rw [show c * x = c * x by ring, mul_zpow, hz2, hz3]
  have hp2 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1 * 2
      * ((k1 : 𝕜) / 2) + 1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * c * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz5 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H13) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (c * x) ^ (-k1) = (c ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show c * x = c * x by ring, mul_zpow, hz4, hz5]
  have hp4 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1 * 2
      * ((k1 : 𝕜) / 2) + 1 + -1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + -1 * 2
      * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * ((c ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H12 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  refine ⟨⟨⟨hp6.1, H13, H14⟩, H13, H16⟩, ⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, H13, hp7.1⟩, H13, hp8.1⟩,
      mul_ne_zero (mul_ne_zero (H7) (H11)) (H1)⟩, hp3.1,
      mul_ne_zero (mul_ne_zero (H7) (H11)) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1)) / x ^ k1) (pow_fraction_pow_denominator L H13 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H13))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H8 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp), h, zero_mul])
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => H1 (by linear_combination (k1 : 𝕜) * h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + 2 * ((k1 : 𝕜) / 2) * p + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction_holds_real : rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .real := rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction_holds_complex : rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_02Rule060XPowerTimesTwoBinomialPowersReduction_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction with
  id := rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate.conditions rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate.body
        rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate.result rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate, rubi01_01_03_02Rule062XPowerTimesBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨H1, k2, hi1⟩, ⟨H2, Ho1⟩, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 := by linear_combination (norm := (field_simp; ring)) (k1 : 𝕜) * hi1
  obtain ⟨H9, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp2 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + 1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) * (c
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hp4 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + 1 + -1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp6 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + (k1 : 𝕜)) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1)
      * (c ^ k1 * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H11 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  refine ⟨⟨hp6.1, hp1.1, H11⟩, ⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, mul_ne_zero (mul_ne_zero (H5) (H3)) (H8)⟩,
      hp3.1, mul_ne_zero (mul_ne_zero (H5) ((zpow_ne_zero k1 H3))) (H8)⟩, ?_⟩
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  generalize P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize c ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize eD1 : -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate_holds_real : rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_03_02Rule062XPowerTimesBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate : CalculusRule := {rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction with
  id := rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate.conditions rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate.body
        rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate.result rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate, rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, ⟨H1, k2, hi2⟩, ⟨H2, Ho1⟩, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hz : (k1 : 𝕜) ≠ 0 := fun h => ‹¬(k1 : 𝕜) / 2 = 0› (by rw [h, zero_div])
  obtain rfl : m = -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 := by linear_combination (norm := (field_simp; ring)) (k1 : 𝕜) * hi2
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H10)).2 (by linear_combination hq1)
  obtain ⟨⟨H12, H13, H14⟩, H15, H16⟩ := hF
  have hp1 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + 1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) * (c
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := 2 * ((k1 : 𝕜) / 2)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hp3 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1 + 1 + -1) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow x ((k1 : 𝕜) / 2)
      * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c * x) ^ k1 = c ^ k1 * x ^ k1 := by
    rw [show c * x = c * x by ring, mul_zpow]
  have hp5 := L.shift (v := c * x) (e := -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + 2
      * ((k1 : 𝕜) / 2)) (r := P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) * (c ^ k1
      * x ^ k1)) 1 k1 H12 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p * (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p * (a2 + b2 * P.pow x ((k1 : 𝕜) / 2))) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := -(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x ((k1 : 𝕜) / 2)) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨hp5.1, H13, H14⟩, H13, H16⟩, ⟨⟨⟨⟨hp1.1, H13, hp6.1⟩, H13, hp7.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H9)) (H3)) (H11)⟩, hp2.1,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H9)) ((zpow_ne_zero k1 H3))) (H11)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a2 * b1) / b2 + b1 * P.pow x ((k1 : 𝕜) / 2)) p
      * P.pow (a2 + b2 * P.pow x ((k1 : 𝕜) / 2)) p * P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜)
      * (k2 : 𝕜) - 1) * b2 ^ 2 * ((k2 : 𝕜) + 1)) / (a2 ^ 2
      * (p - (k2 : 𝕜)))) (pow_fraction_pow_denominator L H13 (q := 2) (k := k1) (by push_cast; ring)) ?_
  have hx1 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : (k1 : 𝕜) ≠ 0 := fun h => H7 (by
    rw [show (k1 : 𝕜) / 2 = (k1 : 𝕜) * (1 / 2) by (field_simp), h, zero_mul])
  have hn2 : p - (k2 : 𝕜) ≠ 0 := fun h => H11 (by linear_combination -(k1 : 𝕜) * h)
  have hn3 : p - (k2 : 𝕜) ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (c * x) (-(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1) = X2 at *
  generalize c ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X5 at *
  generalize P.pow (a2 + b2 * X1) p = X6 at *
  generalize eD1 : -(p * (k1 : 𝕜)) + (k1 : 𝕜) * (k2 : 𝕜) - 1 + 1 = D1 at *
  generalize eD2 : p - (k2 : 𝕜) = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_real : rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_complex : rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_03_02Rule064XPowerTimesTwoBinomialPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Normalize the cubic substitution using `B / (B²)^(1/3)` for the nonzero
coefficient `B`, so no power is taken of a negative base. The logarithms
are continued with absolute values. -/
def rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm with
  id := "integration.rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.pow (.pow (.app2 .mul (.var "b") (.pow (.pow (.pow (.var "b") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2)) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.int 6) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.pow (.pow (.var "b") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 3))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.pow (.pow (.var "b") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.pow (.pow (.var "b") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))))))
  description := "Normalized cubic-binomial antiderivative with real logarithms of absolute values" }

def rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, at `x = 0`. -/
theorem rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm.heads rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm.conditions rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm.body rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedFormAbsoluteValueForm, rubi01_01_03_02Rule067XOverCubicBinomialToTwoThirdsClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_thirds E u).1
  have p2 := fun u => (real_with_heads_pow_defined_thirds E u).2.1
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, pr, p1, p2, p3, ar, ad, realWithHeads_lt, lr, ld, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨a0, KBase0⟩ := hc
  let B := b
  have B0 : B ≠ 0 := KBase0
  have B2 : 0 < B ^ 2 := sq_pos_of_ne_zero B0
  obtain ⟨A3, _, _, A0, _⟩ := rpow_thirds B2
  let A := (B ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have k0' : B * A⁻¹ ≠ 0 := mul_ne_zero B0 (inv_ne_zero A0.ne')
  have hA : A ^ 3 = B ^ 2 := A3
  have k3' : (B * A⁻¹) ^ 3 = B := by
    rw [mul_pow, inv_pow, hA]
    field_simp [B0]
  generalize (B * ((B ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹) = k at *
  have k0 : k ≠ 0 := k0'
  have k3 : k ^ 3 = B := k3'
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 3 := hF.mono fun _ h => by tauto
  have factor (v : ℝ) (hw : W v ^ 3 = a + b * v ^ 3) : W v ^ 3 - k ^ 3 * v ^ 3 = a := by rw [hw, k3]; dsimp only [B]; ring
  have htQ := hF'.self_of_nhds
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 3) :=
    let H := hasDerivAt_cubic_cube_root hQ
    cubic_binomial_substitution_slopes (W := W) (x := v) H.2.1 H.2.2
      (by change W v ^ 2 * (b * v ^ 2 / W v ^ 2) = _; field_simp [show W v ≠ 0 from H.1.ne'])
      H.1.ne' (by rw [factor v H.2.1]; exact a0)
  have H := hasDerivAt_cubic_cube_root htQ
  have hS := slopes t htQ
  refine ⟨_, _, hS.2.2.2.const_mul (k ^ 2)⁻¹, ?_, ?_⟩
  · rw [(rpow_thirds htQ).2.1]
    change t * (W t ^ 2)⁻¹ =
      (k ^ 2)⁻¹ * (k ^ 2 * a * t / (W t ^ 2 * (W t ^ 3 - k ^ 3 * t ^ 3)))
    have w0 : W t ≠ 0 := H.1.ne'
    rw [factor t H.2.1]
    field_simp [a0, w0, k0]
  · filter_upwards [hF'] with v hQ
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have S := slopes v hQ
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | positivity |
        (first | simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.1 |
                 simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.2.1)
    · simp only [sub_eq_add_neg, neg_one_mul, neg_mul, one_mul, W]

end OSR.Rubi
