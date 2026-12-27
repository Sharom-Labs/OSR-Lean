module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_05.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.PowersOfSquares
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: the substitution y = c + d x, over ℝ and over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.x rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.conditions rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.body rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.result rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.integrals rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
      (.var rfl) (by decide)

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.heads rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.heads], fun E _ => rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.heads rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution.heads], fun E _ => rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.x rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.conditions rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.body rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.result rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.integrals rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
      (.var rfl) (by decide)

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.heads rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.heads], fun E _ => rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.heads rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.heads], fun E _ => rubi07_03_05Rule001PowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.x rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.conditions rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.body rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.result rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.integrals rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide)))))
      (.var rfl) (by decide)

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.heads rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.heads], fun E _ => rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.heads rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution.heads], fun E _ => rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.x rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.conditions rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.body rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.result rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.integrals rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide)))))
      (.var rfl) (by decide)

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.heads rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.heads], fun E _ => rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.heads rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.heads], fun E _ => rubi07_03_05Rule002PowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

/-- `rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution` with `-C/d²` for `C/d²` in the remaining integral. The conditions say that `A + B x + C x²` is
`(C/d²) ((c + d x)² - 1)`. -/
def rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected : CalculusRule := {rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution with
  id := rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.id ++ "Corrected"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  conditions := [.eq (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "c") (.int 2)) (.int (-1)))),
    .eq (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")),
    .ne (.var "d") (.int 0)]}

/-- The heads `rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected` uses. -/
noncomputable def rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.heads : List HeadSemantics := []

theorem rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.x rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.conditions rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.body rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.result rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.integrals rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat] at h
        linear_combination -h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat] at h₁ h₂
        simp [evalWithPowers, show rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.x = "x" from rfl, K.pow_ofNat, K.pow_neg_one, hb]
        field_simp
        linear_combination -h₁ + env "c" * h₂))
      (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide)))))
      (.var rfl) (by decide))

theorem rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.heads rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.heads], fun E _ => rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.heads rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected.heads], fun E _ => rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

/-- `rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02` with `-C/d²` for `C/d²` in the remaining integral. The conditions say that `A + B x + C x²` is
`(C/d²) ((c + d x)² - 1)`. -/
def rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected : CalculusRule := {rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 with
  id := rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.id ++ "Corrected"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "C") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  conditions := [.eq (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "c") (.int 2)) (.int (-1)))),
    .eq (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "C")),
    .ne (.var "d") (.int 0)]}

/-- The heads `rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected` uses. -/
noncomputable def rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.heads : List HeadSemantics := []

theorem rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.x rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.conditions rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.body rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.result rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.integrals rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat] at h
        linear_combination -h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat] at h₁ h₂
        simp [evalWithPowers, show rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.x = "x" from rfl, K.pow_ofNat, K.pow_neg_one, hb]
        field_simp
        linear_combination -h₁ + env "c" * h₂))
      (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide)))))
      (.var rfl) (by decide))

theorem rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.heads rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.heads], fun E _ => rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.heads rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected.heads], fun E _ => rubi07_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02Corrected_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

end OSR.Rubi
