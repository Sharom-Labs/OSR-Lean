module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Exponential identities with their value conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed identity without its rule-selection tests. -/
def rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder : CalculusRule := { rubi02_03Rule013ExpOfBinomialInLinearSubstitution with
  id := "integration.rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder"
  conditions := [.ne (.var "d") (.int 0), .rat (.var "n")] }

noncomputable def rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.heads : List HeadSemantics := rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads

theorem rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.x rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.conditions rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.body rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.result
      rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.integrals rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc (.rat (.var "n")) (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.base_pow_of_root_substitution K r))) (by decide))

theorem rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.heads rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.heads, rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.heads, rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

theorem rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.heads rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["a", "b"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.heads, rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE => rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi02_03Rule013ExpOfBinomialInLinearSubstitutionWithRationalOrder.heads, rubi02_03Rule013ExpOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
