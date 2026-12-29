module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_04.StatedRules001To011
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Substitution into a polynomial of a rational power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The order of the written root is the denominator of `n`; the other exponent is unrestricted. -/
def rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder : CalculusRule :=
  { rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution with
    id := "integration.rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.4 P(x) (c x)^m (a x^j+b x^n)^p:9"
    conditions := [.rat (.var "n"),
      .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])] }

noncomputable def rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.heads : List HeadSemantics :=
  rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads

private theorem rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P
      rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.x
      rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.conditions
      rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.body
      rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.result
      rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.integrals rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.fn _ (.cons (.root_pow K r) .nil))) (.pow
    (.app2 _ (.app2 _ (.var rfl) (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable)) (.app2 _ (.var rfl) (.root_pow K r)))
    (.var rfl) (by decide))

theorem rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.heads rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.heads, Heads.isPolynomial, Heads.denominator, rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads], fun E hE => rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.heads rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.heads, Heads.isPolynomial, Heads.denominator, rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads], fun E hE => rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
