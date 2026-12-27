module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedReciprocalRoots
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.2.2.4: roots under one

Rules with `y = 1/(b x)^(1/k)`, by `substitutionHoldsForAllExponents_reciprocal_root`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (_ : PowerIdentities I P) (_ : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.x rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.conditions rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.body rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.result rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.integrals rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.substs := by
  refine substitutionHoldsForAllExponents_root O.pow O.alg D (.inr (.inl ⟨"f", by decide, by decide,
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
  exact .mul_right (.mul_right (.root_pow O.pow r) (.pow (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm O.pow r h0)) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm O.pow r h0)) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm O.pow r h0)) (.var rfl) (by decide))

theorem rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.heads rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.heads, Heads.denominator], fun E hE => rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (PowerIdentities.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.heads rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.heads, Heads.denominator], fun E hE => rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_02_04Rule023XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionCorrected.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (_ : PowerIdentities I P) (_ : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.x rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.conditions rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.body rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.result rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.integrals rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.substs := by
  refine substitutionHoldsForAllExponents_root O.pow O.alg D (.inr (.inl ⟨"f", by decide, by decide,
    fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
  exact .mul_right (.mul_right (.root_pow O.pow r) (.pow (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm O.pow r h0)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm O.pow r h0)) (.var rfl) (by decide))

theorem rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.heads rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.heads, Heads.denominator], fun E hE => rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (PowerIdentities.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.heads]) _ rfl)⟩

theorem rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.heads rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.heads, Heads.denominator], fun E hE => rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_02_04Rule024XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerSubstitutionCorrected.heads]) _ rfl)⟩

end OSR.Rubi
