module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules006To027
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.x rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.conditions rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.body rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.result
      rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.integrals rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl)
    (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.x rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.conditions rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.result
      rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.integrals rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K
    r))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.x rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.conditions rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.result
      rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.integrals rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K
    r))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule027BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.conditions rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.body rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.result rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "s" = s, env "r" = r, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, ⟨k3, rfl⟩, ⟨k4, rfl⟩, -, -, -, -, H1, H2, H3, H4, H5, H6, H7,
      H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, ⟨⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k4 : 𝕜)) (r := x ^ k4) k4 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2] at H12 H14 H15 H16 ⊢
  have hn1 : x ^ k4 * g + f ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := f + g * x ^ k4) (e := (k3 : 𝕜)) (r := (x ^ k4
      * g + f) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show f + g * x ^ k4 = (x ^ k4 * g + f) by ring, ])
  simp only [hp3.2]
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k1) p)) (e := (k2 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x ^ k1) p)) ^ k2) k2 (L.pow.ne_zero _ _ H16)
      (by ring) (rfl)
  simp only [hp4.2]
  refine ⟨⟨⟨⟨⟨hp2.1, H14⟩, H15⟩, hp4.1⟩, hp1.1, hp3.1⟩, ?_⟩
  ring

theorem rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.heads rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.heads], fun E _ => rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.heads rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting.heads], fun E _ => rubi03_04Rule026BinomialPowerTimesPowerOfLinearInLogOfBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
