module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.3.6: roots under one

Rules with `y = 1/(b x)^(1/k)`, by `substitutionHoldsForAllExponents_reciprocal_root`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.x rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.conditions rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.body rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.result rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.integrals rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hn := exists_int_eq_or_pos_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
  exact EqualValuesUpToFactor.insert_factor_before_weight (EqualValuesUpToFactor.insert_factor_before_weight (.mul_right_swapped (EqualValuesUpToFactor.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _))) (.var rfl) (by decide))

theorem rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.heads rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (PowerIdentities.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.heads rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
