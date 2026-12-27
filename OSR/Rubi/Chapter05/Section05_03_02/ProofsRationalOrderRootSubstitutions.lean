module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules017To018
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Denominator substitutions at all rational orders, including integers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The denominator is also defined at integral orders, where the substitution is the identity. -/
def rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder : CalculusRule :=
  { rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution with
    id := "integration.rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:23"
    conditions := [.rat (.var "n")] }

noncomputable def rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.heads : List HeadSemantics := [Heads.denominator]

theorem rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.x rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.conditions rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.body rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.result
      rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.integrals rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.root_pow K r))))) (.var rfl) (by decide))

theorem rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.heads rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.heads, Heads.denominator], fun E hE => rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.heads]) _ rfl)⟩

example :
    let env : String → ℝ := fun k => if k = "b" ∨ k = "n" then 0 else 1
    AllConditionsHold .real .real env rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.conditions ∧
    TermIsDefined .real .real env rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.body := by
  norm_num [rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder, rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, FieldInterpretation.real, PowerExtension.real,
    Complex.mem_slitPlane_iff, Real.one_rpow, Complex.one_cpow, Heads.ratValue?_cast]
  exact ⟨0, by norm_num⟩

theorem rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.heads rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.heads, Heads.denominator], fun E hE => rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.heads]) _ rfl)⟩

example :
    let env : String → ℂ := fun k => if k = "b" ∨ k = "n" then 0 else 1
    AllConditionsHold .complex .complex env rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.conditions ∧
    TermIsDefined .complex .complex env rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder.body := by
  norm_num [rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionEveryRationalOrder, rubi05_03_02Rule017XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Real.one_rpow, Complex.one_cpow, Heads.ratValue?_cast]
  exact ⟨0, by norm_num⟩

/-- The denominator is also defined at integral orders, where the substitution is the identity. -/
def rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder : CalculusRule :=
  { rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution with
    id := "integration.rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder"
    legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.2 (d x)^m (a+b arctan(c x^n))^p:24"
    conditions := [.rat (.var "n")] }

noncomputable def rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.heads : List HeadSemantics := [Heads.denominator]

theorem rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.x rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.conditions rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.body rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.result
      rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.integrals rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide))))) (.var rfl)
    (by decide))

theorem rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.heads rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.heads, Heads.denominator], fun E hE => rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.heads]) _ rfl)⟩

example :
    let env : String → ℝ := fun k => if k = "b" ∨ k = "n" then 0 else 1
    AllConditionsHold .real .real env rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.conditions ∧
    TermIsDefined .real .real env rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.body := by
  norm_num [rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder, rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, FieldInterpretation.real, PowerExtension.real,
    Complex.mem_slitPlane_iff, Real.one_rpow, Complex.one_cpow, Heads.ratValue?_cast]
  exact ⟨0, by norm_num⟩

theorem rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.heads rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.heads, Heads.denominator], fun E hE => rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.heads]) _ rfl)⟩

example :
    let env : String → ℂ := fun k => if k = "b" ∨ k = "n" then 0 else 1
    AllConditionsHold .complex .complex env rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.conditions ∧
    TermIsDefined .complex .complex env rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder.body := by
  norm_num [rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionEveryRationalOrder, rubi05_03_02Rule018XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Real.one_rpow, Complex.one_cpow, Heads.ratValue?_cast]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
