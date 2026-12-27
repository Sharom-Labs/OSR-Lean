module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules015To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: rational root coordinate with the affine denominator carried unchanged -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- Use the root coordinate with only the rationality needed by its denominator. -/
def rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution with
    id := "integration.rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator"
    conditions := [.rat (.var "n")]
    description := "Use the rational root coordinate without excluding zero coefficients or integer orders" }

def rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads

private theorem rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.x rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.conditions rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.body rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.result
      rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.integrals rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.app2 _ (.var rfl) (.root_pow K r)))))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.heads rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.heads, rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.heads, rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.heads rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.heads, rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitutionWithRationalDenominator.heads, rubi07_03_03Rule015LinearInArctanhOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

/-- Use the root coordinate with only the rationality needed by its denominator. -/
def rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution with
    id := "integration.rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator"
    conditions := [.rat (.var "n")]
    description := "Use the rational root coordinate without excluding zero coefficients or integer orders" }

def rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads

private theorem rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.x rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.conditions rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.body rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.result
      rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.integrals rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide)))))) (.pow (.app2 _
    (.var rfl) (.app2 _ (.var rfl) (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.heads rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.heads, rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.heads, rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.heads rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.heads, rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitutionWithRationalDenominator.heads, rubi07_03_03Rule016LinearInArccothOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
