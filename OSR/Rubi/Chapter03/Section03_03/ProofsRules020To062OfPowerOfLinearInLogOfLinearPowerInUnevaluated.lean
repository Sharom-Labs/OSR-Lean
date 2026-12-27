module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule029PolynomialTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule032FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule060FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule062FunctionTimesPowerOfLinearInLogOfLinearPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.x rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.conditions rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.body rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.result
      rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.integrals rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1
    _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_of_root_substitution K r))) (.var
    rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.x rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.conditions rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.body rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.result
      rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.integrals rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.variable_of_root_substitution K r))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads]) _ rfl)⟩

theorem rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads, Heads.denominator], fun E hE => rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
