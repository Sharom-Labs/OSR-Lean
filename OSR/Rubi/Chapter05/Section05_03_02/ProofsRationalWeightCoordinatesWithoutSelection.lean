module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules001To022
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rational weight substitutions for inverse tangent and cotangent -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

def rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight : CalculusRule := { rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution with
  id := "integration.rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:21"
  conditions := [.rat (.var "m")] }

noncomputable def rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.heads : List HeadSemantics := [Heads.denominator]

theorem rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.x rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.conditions rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.body rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.result
      rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.integrals rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable))))) (.var rfl) (by decide))

theorem rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.heads rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.heads, Heads.denominator], fun E hE => rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.heads]) _ rfl)⟩

theorem rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.heads rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.heads, Heads.denominator], fun E hE => rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule013XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionWithRationalWeight.heads]) _ rfl)⟩

def rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight : CalculusRule := { rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution with
  id := "integration.rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:22"
  conditions := [.rat (.var "m")] }

noncomputable def rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.heads : List HeadSemantics := [Heads.denominator]

theorem rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.x rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.conditions rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.body rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.result
      rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.integrals rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.pow (.app2 _ (.var rfl) (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable)) (.int _) (by decide))))) (.var
    rfl) (by decide))

theorem rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.heads rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.heads, Heads.denominator], fun E hE => rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.heads]) _ rfl)⟩

theorem rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.heads rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.heads, Heads.denominator], fun E hE => rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule014XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionWithRationalWeight.heads]) _ rfl)⟩

end

end OSR.Rubi
