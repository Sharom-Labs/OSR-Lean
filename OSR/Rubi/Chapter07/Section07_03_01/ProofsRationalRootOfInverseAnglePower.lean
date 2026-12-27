module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_01.StatedRules007To008
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Inverse-angle power substitutions in the rational root coordinate -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The denominator of the rational exponent determines the root coordinate. -/
def rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution with
    id := "integration.rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator"
    conditions := [.rat (.var "n")]
    description := "Use the rational denominator without tests on the inverse-angle power" }

def rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads

private theorem rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.x rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.conditions rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.body rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.result
      rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.integrals rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.root_pow K r))))) (.var rfl) (by decide))

theorem rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_01Rule007PowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

/-- The denominator of the rational exponent determines the root coordinate. -/
def rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution with
    id := "integration.rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator"
    conditions := [.rat (.var "n")]
    description := "Use the rational denominator without tests on the inverse-angle power" }

def rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads

private theorem rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.x rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.conditions rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.body rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.result
      rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.integrals rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_01Rule008PowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
