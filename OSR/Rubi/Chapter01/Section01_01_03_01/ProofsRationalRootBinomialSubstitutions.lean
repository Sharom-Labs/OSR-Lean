module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules003To057AndUnreleasedRule066AndVersion4_16Rules007To011
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.DenominatorOf
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Substitutions by the denominator root of a rational exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

def rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent : CalculusRule := { rubi01_01_03_01Rule037BinomialPowerSubstitution with
  id := "integration.rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:63"
  conditions := [.rat (.var "n")] }

noncomputable def rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.heads := rubi01_01_03_01Rule037BinomialPowerSubstitution.heads

theorem rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.x rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.conditions rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.body rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.result
      rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.integrals rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow
    K r))) (.var rfl) (by decide))

theorem rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.heads rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01Rule037BinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01Rule037BinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.heads rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01Rule037BinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01Rule037BinomialPowerSubstitution.heads]) _ rfl)⟩

def rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent : CalculusRule := { rubi01_01_03_01Rule051TwoBinomialPowersSubstitution with
  id := "integration.rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:64"
  conditions := [.rat (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.heads := rubi01_01_03_01Rule051TwoBinomialPowersSubstitution.heads

theorem rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.x rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.conditions rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.body rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.result
      rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.integrals rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.substs := by
  refine substitutionHoldsForAllExponents_root_of_denominator_two_mul_n K A L D (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env v y k j hk hy hd hp hn => ?_
  have hc : ∀ s, s ≠ "x" → EqualValues I P (Function.update env "x" v) (Function.update env "x" y)
      (.var s) (.var s) := fun s hs =>
    .var ((Function.update_of_ne hs _ _).trans (Function.update_of_ne hs _ _).symm)
  refine .mul_right ?_ (.pow (.app2 .add (hc "a2" (by decide)) (.app2 .mul (hc "b2" (by decide)) hn))
    (hc "p" (by decide)) (by decide))
  intro h
  obtain ⟨d, e⟩ := EqualValues.pow (.app2 .add (hc "a1" (by decide)) (.app2 .mul (hc "b1" (by decide)) hn))
    (hc "p" (by decide)) (by decide) h
  obtain ⟨d₁, e₁⟩ := hd _ rfl
  have h₀ := K.int_defined y 0 hy
  have h₀' := K.pow_int y 0
  rw [Int.cast_zero] at h₀ h₀'
  obtain ⟨d₂, e₂⟩ := evalWithPowers_pow_shifted_exponent (k := j) (e := .app2 .add (denominatorHeadExpression twoTimesN) (.app2 .mul (.int (-1)) (.int 1)))
    K (Function.update_self "x" y env) hy ⟨d₁, trivial, trivial⟩ (by
      simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_int, e₁, hk]
      push_cast
      ring) h₀
  refine ⟨⟨d₂, d⟩, ?_⟩
  rw [evalWithPowers_mul, e, e₂, h₀', zpow_zero]
  field_simp

theorem rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.heads rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.heads, rubi01_01_03_01Rule051TwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.heads, rubi01_01_03_01Rule051TwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.heads rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.heads, rubi01_01_03_01Rule051TwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent.heads, rubi01_01_03_01Rule051TwoBinomialPowersSubstitution.heads]) _ rfl)⟩

def rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent : CalculusRule := { rubi01_01_03_01Rule057BinomialPowerSubstitution with
  id := "integration.rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:57"
  conditions := [.rat (.var "q")] }

noncomputable def rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.heads := rubi01_01_03_01Rule057BinomialPowerSubstitution.heads

theorem rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.x rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.conditions rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.body rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.result
      rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.integrals rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    (.app2 _ (.var rfl) (.variable_pow_of_root_substitution_exponent_comm K r)) (.var rfl) (by decide)))) (.var rfl) (by decide))

theorem rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.heads rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01Rule057BinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01Rule057BinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.heads rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01Rule057BinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01Rule057BinomialPowerSubstitution.heads]) _ rfl)⟩

def rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent : CalculusRule := { rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitution with
  id := "integration.rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:66"
  conditions := [.rat (.var "q")] }

noncomputable def rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.heads := rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitution.heads

theorem rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.x rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.conditions rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.body rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.result
      rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.integrals rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow
    (.app2 _ (.var rfl) (.variable_pow_of_root_substitution_exponent_comm K r)) (.var rfl) (by decide)))) (.var rfl) (by decide))

theorem rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.heads rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.heads rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent.heads, rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
