module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalRootBase
import OSR.Toolkit.ReciprocalRootSubstitution

/-!
# Substitutions `y = 1/(g x)^(1/k)` with the scale inside the power

Rubi 4.17.3.0 1.1.3.6 #22 substitutes `y = 1/(g x)^(1/k)`, where `k` is the denominator of `m`, and takes `g` out of the powers of `x`, `x^n = g^(-n) y^(-k n)`, for an integer `n` or `g > 0`.
The variant `ScaleInsidePower` keeps `x^n = (1/(g y^k))^n`, and then nothing is asked of `n` or of the sign of `g`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `(1/(g y^k))^n` in place of `g^(-n) y^(-k n)` in the new integral: no condition on `n`, nor on the sign of `g`. -/
def rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower : CalculusRule := { rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution with
  id := rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitution.id ++ "ScaleInsidePower"
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.pow (.var "g") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.var "g") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.app2 .mul (.pow (.var "g") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.var "n")))) (.var "r"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.int 1))) (.int (-1)))))]
  conditions := [.rat (.var "m"), .ne (.var "g") (.int 0)]
  description := "Rubi 4.17.3.0 1.1.3.6 #22, with the scale g inside the power, for every n" }

/-- The heads `rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.x rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.conditions rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.body rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.result rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.integrals rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
  exact EqualValuesUpToFactor.insert_factor_before_weight (EqualValuesUpToFactor.insert_factor_before_weight (.mul_right_swapped (EqualValuesUpToFactor.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (EqualValues.reciprocal_root_base O.pow r h0) (.var rfl) id))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (EqualValues.reciprocal_root_base O.pow r h0) (.var rfl) id))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (EqualValues.reciprocal_root_base O.pow r h0) (.var rfl) id))) (.var rfl) (by decide))

theorem rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.heads rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.heads]) _ rfl)⟩

theorem rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.heads rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.heads, Heads.denominator], fun E hE => rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_06Rule022XPowerTimesThreeBinomialPowersSubstitutionScaleInsidePower.heads]) _ rfl)⟩

end OSR.Rubi
