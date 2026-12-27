module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsExplicitQuadraticPartialFractions
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules049To060OfXPowerTimesQuadraticBinomialPowerOverQuartic
public import OSR.Toolkit.GeometricDivisionExpressions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Geometric division in the quartic coordinate with the other binomial kept intact -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

/-- Split off the finite geometric quotient and leave the original weight untouched. -/
def rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision : CalculusRule :=
  { rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting with
    id := "integration.rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "f") (.var "m"))
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))
      (monomialBinomialExpansion (.var "x") (.var "a") (.var "c") (.var "m") 4))]
    offCutComplex := []
    description := "Separate the finite Laurent quotient and proper fraction of the monomial over the binomial"
    conditions := [.int (.var "m"), .ne (.var "c") (.int 0),
      .or (.ge (.var "m") (.int 0)) (.ne (.var "a") (.int 0))] }

noncomputable def rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.heads : List HeadSemantics := [monomialQuotientHead, monomialRemainderHead]

private theorem rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : I.ext.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env hc t hd => ?_
  simp only [rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision, rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting] at hc hd ⊢
  have hm := hc _ List.mem_cons_self
  have hb := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  read_powers at hm hb ha
  obtain ⟨M, hM⟩ := hm
  have hn := (I.toInt?_eq _ _).1 hM
  have hfour (v : K) : P.pow v 4 = v ^ 4 := by simpa using L.pow.pow_int v 4
  have hsrc := hd
  read_powers at hsrc
  simp only [toInt_neg_one, Option.some.injEq, exists_eq_left', Int.reduceLT, true_implies, hfour] at hsrc
  have hden := L.pow.ne_zero_of_ne_zero_or_powDefined_neg_one hsrc.2.2
  have hneg (h : M < 0) : t ≠ 0 ∧ env "a" ≠ 0 := by
    refine ⟨right_ne_zero_of_mul (L.pow.ne_zero _ _ hsrc.1.1), ?_⟩
    rcases ha with (hp | he) | hz
    · exact False.elim (h.not_gt (L.lt_intCast 0 M (by simpa [← hn] using hp)))
    · exact False.elim (h.ne (Int.cast_injective (α := K) (show (M : K) = ((0 : ℤ) : K) by simpa [hn] using he)))
    · exact hz
  obtain ⟨hd', hv⟩ := read_monomial_binomial_expansion (ρ := Function.update env "x" t) L.pow hQ hR
    (x := .var "x") (a := .var "a") (b := .var "c") (m := .var "m") 4
    trivial trivial trivial trivial (by simpa [evalWithPowers, Function.update_of_ne] using hn)
    (by simpa [evalWithPowers, Function.update_of_ne] using hb)
    (by simpa [evalWithPowers, Function.update_of_ne] using hneg)
    (by simpa [evalWithPowers, Function.update_of_ne, pow_one] using hden)
  have hf : DefinedWithPowers I P (Function.update env "x" t) (.pow (.var "f") (.var "m")) := by
    refine ⟨trivial, trivial, .inr ?_⟩
    read_powers
    rw [hn]
    exact L.pow.int_defined _ _ (left_ne_zero_of_mul (L.pow.ne_zero _ _ hsrc.1.1))
  refine ⟨⟨⟨hf, hd.1.2⟩, hd'⟩, ?_⟩
  change _ * _ = _
  rw [hv]
  read_powers
  simp only [hn, L.pow.pow_int, L.pow.pow_neg_one, hfour, div_eq_mul_inv, mul_zpow]
  ring

theorem rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision_holds_real :
    rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.heads .real := by
  refine ⟨by simp [rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
    (hE monomialQuotientHead (by simp [rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.heads]) _ rfl)

theorem rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision_holds_complex :
    rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
    (hE monomialQuotientHead (by simp [rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi01_02_02_04Rule058XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewritingWithGeometricDivision.heads]) _ rfl)

/-- Split the quartic reciprocal in the coordinate `x²`, retaining both weights. -/
def rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions : CalculusRule :=
  let expansion := rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions
  { rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting with
    id := "integration.rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions"
    integrals := expansion.integrals
    offCutComplex := []
    description := "Split the quadratic denominator in x² without changing either weight"
    conditions := expansion.conditions }

theorem rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_real :
    rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_real

theorem rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_complex :
    rubi01_02_02_04Rule057XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule053XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewritingWithQuadraticPartialFractions_holds_off_all_cuts

end OSR.Rubi
