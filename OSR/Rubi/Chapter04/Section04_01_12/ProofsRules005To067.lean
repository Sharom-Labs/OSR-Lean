module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.HeadFree
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RealRule
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.RootLeaves
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.x rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.result
      rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.integrals rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem?
    (i := 5) rfl))) (hc _ (List.mem_of_getElem? (i := 1) rfl))))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule051XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.x rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.result
      rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.integrals rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem?
    (i := 5) rfl))) (hc _ (List.mem_of_getElem? (i := 1) rfl))))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule052XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.x rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.result
      rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.integrals rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.x rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.result
      rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.integrals rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.x rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.conditions rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.body rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.result
      rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.integrals rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"e", "f", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.base_pow_of_root_substitution K r)))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.x rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.conditions rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.body rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.result
      rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.integrals rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"e", "f", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.base_pow_of_root_substitution K r)))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

end

/-! Substitutions with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate.heads rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate.heads, rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads], fun E _ => substitutionHoldsForAllExponents_withHeadInterpretation E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env H₀ => by
      have hm : ¬ ∃ k : ℤ, env "m" = k := fun ⟨k, h⟩ =>
        (show ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env (.nrat (.var "m")) from (H₀ _ (List.mem_of_getElem?
          (i := 4) rfl))).2 ⟨k, by simpa [evalWithPowers] using h⟩
      have he : 0 < env "e" := by
        simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _ (List.mem_of_getElem? (i := 8) rfl))
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_01_12Rule063XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionNondegenerate] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
        RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
        RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
        RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have k₁ := RealRule.pos_of_not_int hm hF.1
      have hv := (mul_pos_iff_of_pos_left he).1 k₁
      have i₁ : v⁻¹ ^ (-1 * env "n") = v ^ env "n" := by
        rw [neg_one_mul, Real.inv_rpow hv.le, Real.rpow_neg hv.le, inv_inv]
      have k₂ := Real.rpow_pos_of_pos hv (env "m")
      rw [i₁, RealRule.inv_rpow_add_two hv]
      refine ⟨hv.ne', fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), _, RealRule.hasStrictDerivAt_inv hv.ne',
        neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv.ne')), ?_⟩
      · rw [hx, hE "e" (by decide) (by decide), hE "m" (by decide) (by decide)]
        refine ⟨by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), ?_⟩
        rw [Real.mul_rpow he.le hv.le, mul_assoc, mul_assoc, RealRule.rpow_mul_inv_rpow hv, mul_one,
          neg_one_mul]
      · rw [Real.mul_rpow he.le hv.le]
        generalize v ^ env "m" = V at *
        field_simp)⟩

theorem rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate.heads rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate.heads, rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads], fun E _ => substitutionHoldsForAllExponents_withHeadInterpretation E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env H₀ => by
      have hm : ¬ ∃ k : ℤ, env "m" = k := fun ⟨k, h⟩ =>
        (show ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env (.nrat (.var "m")) from (H₀ _ (List.mem_of_getElem?
          (i := 4) rfl))).2 ⟨k, by simpa [evalWithPowers] using h⟩
      have he : 0 < env "e" := by
        simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _ (List.mem_of_getElem? (i := 8) rfl))
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_01_12Rule064XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionNondegenerate] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
        RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
        RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
        RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have k₁ := RealRule.pos_of_not_int hm hF.1
      have hv := (mul_pos_iff_of_pos_left he).1 k₁
      have i₁ : v⁻¹ ^ (-1 * env "n") = v ^ env "n" := by
        rw [neg_one_mul, Real.inv_rpow hv.le, Real.rpow_neg hv.le, inv_inv]
      have k₂ := Real.rpow_pos_of_pos hv (env "m")
      rw [i₁, RealRule.inv_rpow_add_two hv]
      refine ⟨hv.ne', fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), _, RealRule.hasStrictDerivAt_inv hv.ne',
        neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv.ne')), ?_⟩
      · rw [hx, hE "e" (by decide) (by decide), hE "m" (by decide) (by decide)]
        refine ⟨by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), ?_⟩
        rw [Real.mul_rpow he.le hv.le, mul_assoc, mul_assoc, RealRule.rpow_mul_inv_rpow hv, mul_one,
          neg_one_mul]
      · rw [Real.mul_rpow he.le hv.le]
        generalize v ^ env "m" = V at *
        field_simp)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting.conditions rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting.body rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting.result rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerHasValue P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.sin (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting.heads rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting.heads], fun E _ => rubi04_01_12Rule031XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting.conditions rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting.body rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting.result rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerHasValue P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.cos (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting.heads rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting.heads], fun E _ => rubi04_01_12Rule032XPowerTimesPowerOfLinearInCosOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting.conditions rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting.body rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting.result rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp2 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn3 : 1 / e ≠ 0 := by
    rw [show 1 / e = (1) / (e) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerHasValue P (x) (m + -1 * (k1 : 𝕜)) (P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜))) := (Mo.mul hp2 hc1).congr (by
      have hz0 : x ≠ 0 := (L.pow.ne_zero _ _ H2); have hz1 : e ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : e ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : x ^ (-k1 - 1) = (x ^ k1)⁻¹ * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) (-1)
      (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (e * x) ^ (-k1 - 1) = (e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹) := by
    rw [show e * x = e * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m *
      ((e ^ k1)⁻¹ * e⁻¹ * ((x ^ k1)⁻¹ * x⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ *
      (x ^ k1)⁻¹) * P.pow (1 / e) (m + -1 * (k1 : 𝕜)) * x⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp6 := L.shift (v := x) (e := m) (r := P.pow (e * x) m * ((e ^ k1)⁻¹ * (x ^ k1)⁻¹) * P.pow
      (1 / e) (m + -1 * (k1 : 𝕜)) * x ^ k1) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp6.1, H2, H3⟩, ⟨⟨hp1.1, hp2.1⟩, hp3.1, mul_ne_zero (mul_ne_zero ((L.pow_ne H1))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H2)))))) ((L.pow_ne hc1.1))⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 (-k1)
      (by push_cast; ring)) (1 / e) hn3 (by first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm2 : PowerHasValue P (1 / e) (m + -1 * (k1 : 𝕜)) (P.pow (1 / e) (m + -1 * (k1 : 𝕜))) := hc2.congr
      (by have hz0 : e ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp7 := L.shift (v := 1 / e) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (1 / e) (m + -1 *
      (k1 : 𝕜))) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / e) (m + -1 * (k1 : 𝕜)) ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (e * x) m ≠ 0 := (L.pow_ne H1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H2))
  have hx5 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize P.pow (1 / e) (m + -1 * (k1 : 𝕜)) = X5 at *
  generalize I.sin (c + d * X2) = X6 at *
  generalize P.pow (a + b * X6) p = X7 at *
  field_simp
  ring

theorem rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting.heads rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting.heads], fun E _ => rubi04_01_12Rule067XPowerTimesPowerOfLinearInSinOfBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule005SinOfBinomialInLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_12Rule005SinOfBinomialInLinearExpansion.withImaginaryVariable "ι").conditions (rubi04_01_12Rule005SinOfBinomialInLinearExpansion.withImaginaryVariable "ι").body (rubi04_01_12Rule005SinOfBinomialInLinearExpansion.withImaginaryVariable "ι").result (rubi04_01_12Rule005SinOfBinomialInLinearExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_12Rule005SinOfBinomialInLinearExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_12Rule005SinOfBinomialInLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((ι) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((-ι) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub (-I.sin (c + d * P.pow (e + f * x) n)) hq1 ?_
  ring

theorem rubi04_01_12Rule005SinOfBinomialInLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule005SinOfBinomialInLinearExpansion.heads rubi04_01_12Rule005SinOfBinomialInLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule005SinOfBinomialInLinearExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_12Rule005SinOfBinomialInLinearExpansion.heads]) rubi04_01_12Rule005SinOfBinomialInLinearExpansion (by decide) (by decide)
      (rubi04_01_12Rule005SinOfBinomialInLinearExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule006CosOfBinomialInLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_12Rule006CosOfBinomialInLinearExpansion.withImaginaryVariable "ι").conditions (rubi04_01_12Rule006CosOfBinomialInLinearExpansion.withImaginaryVariable "ι").body (rubi04_01_12Rule006CosOfBinomialInLinearExpansion.withImaginaryVariable "ι").result (rubi04_01_12Rule006CosOfBinomialInLinearExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_12Rule006CosOfBinomialInLinearExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_12Rule006CosOfBinomialInLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((1) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((1) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  ring

theorem rubi04_01_12Rule006CosOfBinomialInLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule006CosOfBinomialInLinearExpansion.heads rubi04_01_12Rule006CosOfBinomialInLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule006CosOfBinomialInLinearExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_12Rule006CosOfBinomialInLinearExpansion.heads]) rubi04_01_12Rule006CosOfBinomialInLinearExpansion (by decide) (by decide)
      (rubi04_01_12Rule006CosOfBinomialInLinearExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule015SinOfBinomialInLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_12Rule015SinOfBinomialInLinearExpansion.withImaginaryVariable "ι").conditions (rubi04_01_12Rule015SinOfBinomialInLinearExpansion.withImaginaryVariable "ι").body (rubi04_01_12Rule015SinOfBinomialInLinearExpansion.withImaginaryVariable "ι").result (rubi04_01_12Rule015SinOfBinomialInLinearExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_12Rule015SinOfBinomialInLinearExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_12Rule015SinOfBinomialInLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((ι) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((-ι) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub (-I.sin (c + d * P.pow (e + f * x) n)) hq1 ?_
  ring

theorem rubi04_01_12Rule015SinOfBinomialInLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule015SinOfBinomialInLinearExpansion.heads rubi04_01_12Rule015SinOfBinomialInLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule015SinOfBinomialInLinearExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_12Rule015SinOfBinomialInLinearExpansion.heads]) rubi04_01_12Rule015SinOfBinomialInLinearExpansion (by decide) (by decide)
      (rubi04_01_12Rule015SinOfBinomialInLinearExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule016CosOfBinomialInLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_12Rule016CosOfBinomialInLinearExpansion.withImaginaryVariable "ι").conditions (rubi04_01_12Rule016CosOfBinomialInLinearExpansion.withImaginaryVariable "ι").body (rubi04_01_12Rule016CosOfBinomialInLinearExpansion.withImaginaryVariable "ι").result (rubi04_01_12Rule016CosOfBinomialInLinearExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_12Rule016CosOfBinomialInLinearExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_12Rule016CosOfBinomialInLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((1) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((1) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow (e + f * x) n) (u := c + d * P.pow (e + f * x) n) (by ring)) ?_
  ring

theorem rubi04_01_12Rule016CosOfBinomialInLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule016CosOfBinomialInLinearExpansion.heads rubi04_01_12Rule016CosOfBinomialInLinearExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule016CosOfBinomialInLinearExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_12Rule016CosOfBinomialInLinearExpansion.heads]) rubi04_01_12Rule016CosOfBinomialInLinearExpansion (by decide) (by decide)
      (rubi04_01_12Rule016CosOfBinomialInLinearExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι").conditions (rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι").body (rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι").result (rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H4, H5⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (e * x) m * ι) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (e * x) m * ι)) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub (-(P.pow (e * x) m * I.sin (c + d * P.pow x n))) hq1 ?_
  ring

theorem rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion.heads rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion.heads]) rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion (by decide) (by decide)
      (rubi04_01_12Rule039XPowerTimesSinOfBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" (rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι").conditions (rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι").body (rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι").result (rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H4, H5⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (e * x) m) / 2) (H.exp_neg hq1 (v := -1 * c * ι + -1 * d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (e * x) m) / 2) (H.exp hq1 (v := c * ι + d * ι * P.pow x n) (u := c + d * P.pow x n) (by ring)) ?_
  ring

theorem rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion.heads rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion.heads]) rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion (by decide) (by decide)
      (rubi04_01_12Rule040XPowerTimesCosOfBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E))⟩

end

end OSR.Rubi
