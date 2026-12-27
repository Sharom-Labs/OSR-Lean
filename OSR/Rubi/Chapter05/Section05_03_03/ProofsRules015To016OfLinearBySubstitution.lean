module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules003To016
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

def rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot : CalculusRule := { rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution with
  id := "integration.rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:21"
  conditions := [.rat (.var "n"), .nint (.var "n")] }

noncomputable def rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads : List HeadSemantics := rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.x rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.conditions rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.body rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.result
      rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.integrals rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.app2 _ (.var rfl) (.root_pow K r)))))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.x rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.conditions rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.body rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.result
      rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.integrals rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.substs :=
  SubstitutionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot]))
    (rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_of_laws K A L D)

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

def rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot : CalculusRule := { rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution with
  id := "integration.rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:22"
  conditions := [.rat (.var "n"), .nint (.var "n")] }

noncomputable def rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads : List HeadSemantics := rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.x rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.conditions rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.body rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.result
      rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.integrals rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide)))))) (.pow (.app2 _
    (.var rfl) (.app2 _ (.var rfl) (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.x rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.conditions rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.body rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.result
      rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.integrals rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.substs :=
  SubstitutionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot]))
    (rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_of_laws K A L D)

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionWithNontrivialRoot.heads, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

/-! The written root substitution is also an identity when its degree is one. -/

def rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders : CalculusRule := { rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution with
  id := "integration.rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:21"
  conditions := [.rat (.var "n")] }

noncomputable def rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.heads : List HeadSemantics := rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.x rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.conditions rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.body rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.result
      rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.integrals rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.app2 _ (.var rfl) (.root_pow K r)))))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.heads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.heads, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.heads, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.heads rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.heads, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitutionAtRationalOrders.heads, rubi05_03_03Rule015LinearInArctanOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

def rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders : CalculusRule := { rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution with
  id := "integration.rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.3 (d+e x)^m (a+b arctan(c x^n))^p:22"
  conditions := [.rat (.var "n")] }

noncomputable def rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.heads : List HeadSemantics := rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.x rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.conditions rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.body rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.result
      rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.integrals rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.app1 _ (.pow (.app2 _ (.var rfl) (.root_pow K r)) (.int _) (by decide)))))) (.pow (.app2 _
    (.var rfl) (.app2 _ (.var rfl) (.variable_of_root_substitution K r))) (.int _) (by decide))

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.heads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.heads, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.heads, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.heads rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.heads, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitutionAtRationalOrders.heads, rubi05_03_03Rule016LinearInArccotOfXPowerOverLinearSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
