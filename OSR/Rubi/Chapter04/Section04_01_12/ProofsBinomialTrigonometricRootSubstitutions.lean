module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Root substitutions for trigonometric powers of binomial phases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

def rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions : CalculusRule := { rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution with
  id := "integration.rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:89"
  conditions := [.rat (.var "n"), .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.heads : List HeadSemantics := rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads

theorem rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.x rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.conditions rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.body rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.result
      rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.integrals rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"e", "f", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.base_pow_of_root_substitution K r)))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.heads rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.heads, rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.heads, rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.heads rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.heads, rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitutionDenominatorConditions.heads, rubi04_01_12Rule013PowerOfLinearInSinOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

def rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions : CalculusRule := { rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution with
  id := "integration.rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:90"
  conditions := [.rat (.var "n"), .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.heads : List HeadSemantics := rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads

theorem rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.x rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.conditions rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.body rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.result
      rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.integrals rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"e", "f", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.base_pow_of_root_substitution K r)))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.heads rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.heads, rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.heads, rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.heads rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.heads, rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitutionDenominatorConditions.heads, rubi04_01_12Rule014PowerOfLinearInCosOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

def rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions : CalculusRule := { rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution with
  id := "integration.rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:91"
  conditions := [.rat (.var "n")] }

noncomputable def rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.heads : List HeadSemantics := rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads

theorem rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.x rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.conditions rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.body rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.result
      rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.integrals rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.heads rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.heads, rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.heads, rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.heads rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.heads, rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionDenominatorConditions.heads, rubi04_01_12Rule065XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)⟩

def rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions : CalculusRule := { rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution with
  id := "integration.rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:92"
  conditions := [.rat (.var "n")] }

noncomputable def rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.heads : List HeadSemantics := rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads

theorem rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.x rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.conditions rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.body rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.result
      rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.integrals rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.heads rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.heads, rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.heads, rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)⟩

theorem rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.heads rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.heads, rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator], fun E hE => rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionDenominatorConditions.heads, rubi04_01_12Rule066XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
