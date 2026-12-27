module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules001To022AndUnreleasedRule022AndVersion4_16Rules011To019
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalRootPolynomial
import OSR.Toolkit.ReciprocalRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.3.6: roots under one, with a polynomial

The rule with `y = 1/(b x)^(1/k)` and a polynomial factor, by `substitutionHoldsForAllExponents_reciprocal_root`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (J : PowerIdentities I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.x rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.conditions rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.body rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.result rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.integrals rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 1) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hn := exists_int_eq_or_pos_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have hj := hc _ (List.mem_of_getElem? (i := 2) rfl)
  exact EqualValuesUpToFactor.insert_factor_before_weight (EqualValuesUpToFactor.reciprocal_root_polynomial O.pow hP hX (hc _ (List.mem_of_getElem? (i := 0) rfl))
    (hc _ (List.mem_of_getElem? (i := 5) rfl)) r h0)
    (.pow (.app2 _ (.app2 _ (.var rfl) (EqualValues.reciprocal_root O J L r h0 hn (evalWithPowers_neg_one_mul_variable rfl) (evalWithPowers_neg_denominator_mul_variable r _)))
      (EqualValues.reciprocal_root O J L r h0 (exists_int_eq_or_pos_of_eq_two_mul hj hn) (evalWithPowers_neg_two_mul_variable hj rfl)
        (evalWithPowers_neg_two_mul_denominator_mul_variable r _ hj))) (.var rfl) (by decide))

theorem rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads, Heads.denominator, Heads.isPolynomial, Heads.polynomialDegree], fun E hE => rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (PowerIdentities.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E) (hE Heads.denominator (by simp [rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)
    (hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads, Heads.denominator, Heads.isPolynomial, Heads.polynomialDegree], fun E hE => rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E) (hE Heads.denominator (by simp [rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)
    (hE Heads.isPolynomial (by simp [rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_03_06Rule016XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
