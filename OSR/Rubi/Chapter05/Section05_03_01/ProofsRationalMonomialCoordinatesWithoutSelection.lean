module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_01.StatedRules003To008
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rational monomial substitutions without selection tests -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

def rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent : CalculusRule := { rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitution with
  id := "integration.rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:9"
  conditions := [.rat (.var "n")] }

noncomputable def rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.heads : List HeadSemantics := [Heads.denominator]

theorem rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.x rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.conditions rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.body rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.result
      rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.integrals rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.root_pow K r))))) (.var rfl) (by decide))

theorem rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.heads rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.heads, Heads.denominator], fun E hE => rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.heads]) _ rfl)⟩

theorem rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.heads rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.heads, Heads.denominator], fun E hE => rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_01Rule007PowerOfLinearInArctanOfXPowerSubstitutionWithRationalExponent.heads]) _ rfl)⟩

def rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent : CalculusRule := { rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitution with
  id := "integration.rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:10"
  conditions := [.rat (.var "n")] }

noncomputable def rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.heads : List HeadSemantics := [Heads.denominator]

theorem rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.x rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.conditions rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.body rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.result
      rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.integrals rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.heads rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.heads, Heads.denominator], fun E hE => rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.heads]) _ rfl)⟩

theorem rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.heads rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.heads, Heads.denominator], fun E hE => rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_01Rule008PowerOfLinearInArccotOfXPowerSubstitutionWithRationalExponent.heads]) _ rfl)⟩

end

end OSR.Rubi
