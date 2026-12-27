module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.3.2: roots under one

Rules with `y = 1/(b x)^(1/k)`, by `substitutionHoldsForAllExponents_reciprocal_root`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.x rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.result rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hn := exists_int_eq_or_pos_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
  exact .mul_right_swapped (EqualValuesUpToFactor.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _))) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (PowerIdentities.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule075XPowerTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.x rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.result rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hn := exists_int_eq_or_pos_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
  exact EqualValuesUpToFactor.insert_factor_before_weight (.mul_right_swapped (EqualValuesUpToFactor.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _))) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (PowerIdentities.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule076XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
