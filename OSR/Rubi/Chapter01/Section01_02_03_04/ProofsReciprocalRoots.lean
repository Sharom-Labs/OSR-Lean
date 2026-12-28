module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedReciprocalRoots
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.3.4: roots under one

Rules with `y = 1/(b x)^(1/k)`, by `substitutionHoldsForAllExponents_reciprocal_root`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hn := exists_int_eq_or_pos_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hj := hc _ (List.mem_of_getElem? (i := 1) rfl)
  exact EqualValuesUpToFactor.insert_factor_before_weight (.mul_right_swapped (EqualValuesUpToFactor.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _))) (EqualValues.reciprocal_root O J L r h0 (exists_int_eq_or_pos_of_eq_two_mul hj hn) (evalWithPowers_neg_two_mul_variable hj rfl) (evalWithPowers_neg_two_mul_denominator_mul_variable r _ hj))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (PowerIdentities.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.x rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.body rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.result rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hn := exists_int_eq_or_pos_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hj := hc _ (List.mem_of_getElem? (i := 1) rfl)
  exact EqualValuesUpToFactor.insert_factor_before_weight (.mul_right_swapped (EqualValuesUpToFactor.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 (exists_int_eq_or_pos_of_eq_two_mul hj hn) (evalWithPowers_neg_two_mul_variable hj rfl) (evalWithPowers_neg_two_mul_denominator_mul_variable r _ hj))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (PowerIdentities.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (_ : PowerIdentities I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.x rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.conditions rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.body rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.result rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.integrals rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.substs := by
  refine substitutionHoldsForAllExponents_root O.pow O.alg D (.inr (.inl ⟨"f", by decide, by decide,
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 1) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hn := exists_int_eq_or_pos_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hj := hc _ (List.mem_of_getElem? (i := 0) rfl)
  exact .mul_right (.mul_right (.root_pow O.pow r) (.pow (.app2 _ (.var rfl) (EqualValues.mul_pow_of_scaled_root_substitution_of_int_or_pos O L r h0 hn ⟨trivial, rfl⟩ r.evalWithPowers_denominator_mul_variable)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (EqualValues.mul_pow_of_scaled_root_substitution_of_int_or_pos O L r h0 (exists_int_eq_or_pos_of_eq_two_mul hj hn) (evalWithPowers_two_mul_variable hj rfl) (r.evalWithPowers_two_mul_denominator_mul_variable hj))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (PowerIdentities.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule026XPowerTimesTwoBinomialPowersSubstitutionCorrected.heads]) _ rfl)⟩

end OSR.Rubi
