module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules003To066
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.HeadFree
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RealRule
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule003PowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule004PowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule011PowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule012PowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule043XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule044XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule065XPowerTimesPowerOfLinearInSinhOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule066XPowerTimesPowerOfLinearInCoshOfBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.x rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.conditions rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.body rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.result
      rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.integrals rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.heads rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.heads rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.x rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.conditions rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.body rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.result
      rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.integrals rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.heads rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.heads rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.x rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.body rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.result
      rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.integrals rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem?
    (i := 5) rfl))) (hc _ (List.mem_of_getElem? (i := 1) rfl))))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.x rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.body rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.result
      rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.integrals rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem?
    (i := 5) rfl))) (hc _ (List.mem_of_getElem? (i := 1) rfl))))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.x rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.conditions rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.body rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.result
      rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.integrals rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.x rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.conditions rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.body rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.result
      rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.integrals rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads]) _ rfl)⟩

end

/-! Substitutions with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate.heads rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate.heads, rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution.heads], fun E _ => substitutionHoldsForAllExponents_withHeadInterpretation E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env H₀ => by
      have hm : ¬ ∃ k : ℤ, env "m" = k := fun ⟨k, h⟩ =>
        (show ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env (.nrat (.var "m")) from (H₀ _ (List.mem_of_getElem?
          (i := 3) rfl))).2 ⟨k, by simpa [evalWithPowers] using h⟩
      have he : 0 < env "e" := by
        simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _ (List.mem_of_getElem? (i := 8) rfl))
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate] at hF ⊢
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

theorem rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate.heads rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate.heads, rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution.heads], fun E _ => substitutionHoldsForAllExponents_withHeadInterpretation E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env H₀ => by
      have hm : ¬ ∃ k : ℤ, env "m" = k := fun ⟨k, h⟩ =>
        (show ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env (.nrat (.var "m")) from (H₀ _ (List.mem_of_getElem?
          (i := 3) rfl))).2 ⟨k, by simpa [evalWithPowers] using h⟩
      have he : 0 < env "e" := by
        simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _ (List.mem_of_getElem? (i := 8) rfl))
      refine ⟨-(env "e") ^ env "m", fun v => v⁻¹, fun v hF => ?_⟩
      dsimp only [rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate] at hF ⊢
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

end OSR.Rubi
