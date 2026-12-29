module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules005To047
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules010To053
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section

/-!
# Polynomial substitutions for any rational root order

The denominator of the rational order supplies the natural root degree. At an integer
order the degree is one, so the same substitution certificate still applies. The power
and root laws supply the domain restrictions at an evaluation point; the old search
selectors on coefficients and unrelated exponents play no part in that certificate.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The written denominator head applies to rational orders, including integers. -/
def rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder : CalculusRule :=
  { rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution with
    id := "integration.rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:46"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .rat (.var "n")] }

noncomputable def rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads : List HeadSemantics :=
  rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads

private theorem rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.x
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.conditions
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.body
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.result
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.integrals
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.fn _ (.cons (.variable_of_root_substitution K r) .nil))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE =>
    rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE =>
    rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_03_07Rule043PolynomialTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

/-- The written denominator head applies to rational orders, including integers. -/
def rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder : CalculusRule :=
  { rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution with
    id := "integration.rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:48"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
      .rat (.var "n"),
      .ne (.var "d") (.int 0)] }

noncomputable def rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.heads : List HeadSemantics :=
  rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads

private theorem rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder_holds_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.x
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.conditions
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.body
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.result
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.integrals
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.fn _ (.cons (.variable_of_linear_root_substitution_root_first K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)))) .nil)) (.var rfl) (by decide)))
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.base_pow_of_root_substitution K r))) (.var rfl) (by decide))

theorem rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.heads
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE =>
    rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.heads
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE =>
    rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_03_07Rule053PolynomialPowerTimesPowerOfBinomialInLinearSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
