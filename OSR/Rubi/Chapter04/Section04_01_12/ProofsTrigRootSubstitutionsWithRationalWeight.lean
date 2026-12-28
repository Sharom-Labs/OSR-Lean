module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ReciprocalRootSubstitution

@[expose] public section
noncomputable section

/-! # Rational-order root substitution beside arbitrary trigonometric powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep the rational weight used by the denominator head, the written scale, and the integer-or-positive-scale
choice for splitting the phase power. -/
def rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight : CalculusRule := { rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution with
  id := "integration.rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:85"
  conditions := [.rat (.var "m"),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.heads := rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads

theorem rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (O : InterpretationLawsNearPoint I P) (L : PowersOfNaturalRootsLaw P)
    (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.x rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.conditions rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.body rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.result
      rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.integrals rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.substs :=
  substitutionHoldsForAllExponents_root K O.alg D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => by
      have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
      have hn := exists_int_eq_or_pos_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
      exact .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
        (.app1 _ (.app2 _ (.var rfl) (EqualValues.mul_pow_of_scaled_root_substitution_of_int_or_pos
          O L r h0 hn ⟨trivial, rfl⟩ r.evalWithPowers_denominator_mul_variable))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.heads rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.heads, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (InterpretationLawsNearPoint.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.heads, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.heads rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.heads, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (InterpretationLawsNearPoint.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight.heads, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)⟩


theorem rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight_instance_real :
    let r := rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" || s = "e" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  norm_num [rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane]
  exact ⟨0, by norm_num⟩

theorem rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight_instance_complex :
    let r := rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" || s = "e" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  norm_num [rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionWithRationalWeight, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane]
  exact ⟨0, by norm_num⟩

/-- Keep the rational weight used by the denominator head, the written scale, and the integer-or-positive-scale
choice for splitting the phase power. -/
def rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight : CalculusRule := { rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution with
  id := "integration.rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:86"
  conditions := [.rat (.var "m"),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.heads := rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads

theorem rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (O : InterpretationLawsNearPoint I P) (L : PowersOfNaturalRootsLaw P)
    (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.x rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.conditions rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.body rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.result
      rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.integrals rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.substs :=
  substitutionHoldsForAllExponents_root K O.alg D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => by
      have h0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
      have hn := exists_int_eq_or_pos_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
      exact .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
        (.app1 _ (.app2 _ (.var rfl) (EqualValues.mul_pow_of_scaled_root_substitution_of_int_or_pos
          O L r h0 hn ⟨trivial, rfl⟩ r.evalWithPowers_denominator_mul_variable))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.heads rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.heads, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (InterpretationLawsNearPoint.realWithHeads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.heads, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.heads rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.heads, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (InterpretationLawsNearPoint.complexWithHeads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight.heads, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)⟩


theorem rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight_instance_real :
    let r := rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" || s = "e" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  norm_num [rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane]
  exact ⟨0, by norm_num⟩

theorem rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight_instance_complex :
    let r := rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" || s = "e" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  norm_num [rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionWithRationalWeight, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
