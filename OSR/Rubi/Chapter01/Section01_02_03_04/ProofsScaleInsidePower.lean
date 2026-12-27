module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalRootBase
import OSR.Toolkit.ReciprocalRootSubstitution

/-!
# Substitutions `y = 1/(f x)^(1/k)` with the scale inside the powers

Rubi 4.17.3.0 1.2.3.4 #77 and #78 substitute `y = 1/(f x)^(1/k)`, where `k` is the denominator of `m`, and take `f` out of the powers of `x`, `x^n = f^(-n) y^(-k n)`, for an integer `n` or `f > 0`.
The variants `ScaleInsidePower` keep `x^n = (1/(f y^k))^n`, and then nothing is asked of `n` or of the sign of `f`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `(1/(f y^k))^n` and `(1/(f y^k))^n2` in place of `f^(-n) y^(-k n)` and `f^(-2 n) y^(-2 k n)` in the new integral: no condition on `n` and `n2`, nor on the sign of `f`. -/
def rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.id ++ "ScaleInsidePower"
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .mul (.pow (.var "f") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.pow (.var "f") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.pow (.var "f") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.var "n2")))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.int 1))) (.int (-1)))))]
  conditions := [.rat (.var "m"), .ne (.var "f") (.int 0)]
  description := "Rubi 4.17.3.0 1.2.3.4 #77, with the scale f inside the powers, for every n and n2" }

/-- The heads `rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.x rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.conditions rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.body rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.result rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.integrals rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
  exact EqualValuesUpToFactor.insert_factor_before_weight (.mul_right_swapped (EqualValuesUpToFactor.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (EqualValues.reciprocal_root_base O.pow r h0) (.var rfl) id))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (EqualValues.reciprocal_root_base O.pow r h0) (.var rfl) id))) (.app2 _ (.var rfl) (.pow (EqualValues.reciprocal_root_base O.pow r h0) (.var rfl) id))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.heads rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.heads rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionScaleInsidePower.heads]) _ rfl)⟩

/-- `(1/(f y^k))^n` and `(1/(f y^k))^n2` in place of `f^(-n) y^(-k n)` and `f^(-2 n) y^(-2 k n)` in the new integral: no condition on `n` and `n2`, nor on the sign of `f`. -/
def rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower : CalculusRule := { rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitution.id ++ "ScaleInsidePower"
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.app2 .mul (.pow (.var "f") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.app2 .mul (.pow (.var "f") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))))) (.var "n2")))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.int 1))) (.int (-1)))))]
  conditions := [.rat (.var "m"), .ne (.var "f") (.int 0)]
  description := "Rubi 4.17.3.0 1.2.3.4 #78, with the scale f inside the powers, for every n and n2" }

/-- The heads `rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (O : InterpretationLawsNearPoint I P)
    (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.x rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.conditions rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.body rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.result rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.integrals rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.substs := by
  refine substitutionHoldsForAllExponents_reciprocal_root O.pow O.alg D
    (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
  exact EqualValuesUpToFactor.insert_factor_before_weight (.mul_right_swapped (EqualValuesUpToFactor.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (EqualValues.reciprocal_root_base O.pow r h0) (.var rfl) id))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow (EqualValues.reciprocal_root_base O.pow r h0) (.var rfl) id))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.heads rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.heads rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule078XPowerTimesTwoBinomialPowersSubstitutionScaleInsidePower.heads]) _ rfl)⟩

end OSR.Rubi
