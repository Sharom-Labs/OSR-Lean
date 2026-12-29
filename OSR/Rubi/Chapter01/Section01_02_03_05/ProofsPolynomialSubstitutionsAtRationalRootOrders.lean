module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules009To024AndVersion4_16Rule010
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootSubstitution

@[expose] public section

/-!
# Polynomial substitutions for any rational root order

The denominator of the rational order supplies the natural root degree. At an integer
order the degree is one, so the same substitution certificate still applies. The power
and root laws supply the domain restrictions at an evaluation point; the old search
selectors on coefficients and unrelated exponents play no part in that certificate.

The two trinomial powers use the same substitution: writing `D` for the denominator,
the new variables carry orders `D*n` and `2*D*n`. The relation `n2 = 2*n` is retained
because it is the balance used to identify the second transformed power.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The written denominator head applies to rational orders, including integers. -/
def rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder : CalculusRule :=
  { rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution with
    id := "integration.rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:19"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .rat (.var "n"),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads : List HeadSemantics :=
  rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads

private theorem rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.x
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.conditions
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.body
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.result
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.integrals
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D
    (.inl ⟨rfl, rfl⟩)
    (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 1) rfl)).2)
    fun _ hc _ _ _ _ r =>
      .mul_right
        (.variable_pow_denominator_sub_one_mul_of_root_substitution K r
          (.fn _ (.cons (.variable_of_root_substitution K r) .nil)))
        (.pow
          (.app2 _
            (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))
            (.app2 _ (.var rfl)
              (.any_power_of_root_substitution L r
                (r.evalWithPowers_two_mul_denominator_mul_variable
                  (hc _ (List.mem_of_getElem? (i := 2) rfl))))))
          (.var rfl)
          (by decide))


theorem rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads,
      Heads.isPolynomial, Heads.denominator],
    fun E hE =>
    rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.realWithHeads E)
      (Toolkit.PowerAlgebraLaws.real_with_heads E)
      (PowersOfNaturalRootsLaw.realWithHeads E)
      (hE Heads.denominator
        (by simp [rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
          rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads,
      Heads.isPolynomial, Heads.denominator],
    fun E hE =>
    rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.complexWithHeads E)
      (Toolkit.PowerAlgebraLaws.complex_with_heads E)
      (PowersOfNaturalRootsLaw.complexWithHeads E)
      (hE Heads.denominator
        (by simp [rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
          rubi01_02_03_05Rule018PolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
