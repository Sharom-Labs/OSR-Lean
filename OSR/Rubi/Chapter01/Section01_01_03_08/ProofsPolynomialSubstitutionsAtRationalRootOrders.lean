module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules003To028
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
def rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder : CalculusRule :=
  { rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution with
    id := "integration.rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:20"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .rat (.var "p"),
      .ne (.var "b") (.int 0)] }

noncomputable def rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.heads : List HeadSemantics :=
  rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads

private theorem rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.x
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.conditions
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.body
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.result
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.integrals
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_mul_base_pow_of_root_substitution K r (.pow (.mul_variable_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.var rfl) (by decide)) (.fn _ (.cons (.variable_of_linear_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)))) .nil))

theorem rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE =>
    rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE =>
    rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads]) _ rfl)⟩

/-- The written denominator head applies to rational orders, including integers. -/
def rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder : CalculusRule :=
  { rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution with
    id := "integration.rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:29"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .rat (.var "n")] }

noncomputable def rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads : List HeadSemantics :=
  rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads

private theorem rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.x
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.conditions
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.body
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.result
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.integrals
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.fn _ (.cons (.variable_of_root_substitution K r)
    .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE =>
    rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads,
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE =>
    rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws
      (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitutionAtAnyRationalRootOrder.heads, rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
