module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules001To022AndUnreleasedRule022AndVersion4_16Rules011To019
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
def rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder : CalculusRule :=
  { rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution with
    id := "integration.rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:26"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .rat (.var "n"),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads : List HeadSemantics :=
  rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads

private theorem rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.x
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.conditions
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.body
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.result
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.integrals
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D
    (.inl ⟨rfl, rfl⟩)
    (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 1) rfl)).2)
    fun _ hc _ _ _ _ r =>
      .mul_right
        (.mul_right
          (.any_power_of_root_substitution K L r)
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


theorem rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads,
      Heads.isPolynomial, Heads.denominator],
    fun E hE =>
    rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.realWithHeads E)
      (Toolkit.PowerAlgebraLaws.real_with_heads E)
      (PowersOfNaturalRootsLaw.realWithHeads E)
      (hE Heads.denominator
        (by simp [rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
          rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads,
      Heads.isPolynomial, Heads.denominator],
    fun E hE =>
    rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.complexWithHeads E)
      (Toolkit.PowerAlgebraLaws.complex_with_heads E)
      (PowersOfNaturalRootsLaw.complexWithHeads E)
      (hE Heads.denominator
        (by simp [rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
          rubi01_02_03_06Rule018XPowerTimesPolynomialTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
