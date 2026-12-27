module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
public import OSR.Toolkit.GeometricDivisionExpressions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Geometric division with the logarithmic or inverse-angle factor kept intact -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

/-- Split off the finite geometric quotient and leave the original weight untouched. -/
def rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision : CalculusRule :=
  { rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting with
    id := "integration.rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision"
    integrals := [("I1", .app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (monomialBinomialExpansion (.var "x") (.var "f") (.var "g") (.var "m") 1))]
    offCutComplex := []
    description := "Separate the finite Laurent quotient and proper fraction of the monomial over the binomial"
    conditions := [.int (.var "m"), .ne (.var "g") (.int 0),
      .or (.ge (.var "m") (.int 0)) (.ne (.var "f") (.int 0))] }

noncomputable def rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.heads : List HeadSemantics := [monomialQuotientHead, monomialRemainderHead]

private theorem rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : I.ext.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env hc t hd => ?_
  simp only [rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision, rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewriting] at hc hd ⊢
  have hm := hc _ List.mem_cons_self
  have hb := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  read_powers at hm hb ha
  obtain ⟨M, hM⟩ := hm
  have hn := (I.toInt?_eq _ _).1 hM
  have hsrc := hd
  read_powers at hsrc
  simp only [toInt_neg_one, Option.some.injEq, exists_eq_left', Int.reduceLT, true_implies, L.pow.pow_one] at hsrc
  have hden := L.pow.ne_zero_of_ne_zero_or_powDefined_neg_one hsrc.2
  have hneg (h : M < 0) : t ≠ 0 ∧ env "f" ≠ 0 := by
    refine ⟨L.pow.ne_zero _ _ hsrc.1.1, ?_⟩
    rcases ha with (hp | he) | hz
    · exact False.elim (h.not_gt (L.lt_intCast 0 M (by simpa [← hn] using hp)))
    · exact False.elim (h.ne (Int.cast_injective (α := K) (show (M : K) = ((0 : ℤ) : K) by simpa [hn] using he)))
    · exact hz
  obtain ⟨hd', hv⟩ := read_monomial_binomial_expansion (ρ := Function.update env "x" t) L.pow hQ hR
    (x := .var "x") (a := .var "f") (b := .var "g") (m := .var "m") 1
    trivial trivial trivial trivial (by simpa [evalWithPowers, Function.update_of_ne] using hn)
    (by simpa [evalWithPowers, Function.update_of_ne] using hb)
    (by simpa [evalWithPowers, Function.update_of_ne] using hneg)
    (by simpa [evalWithPowers, Function.update_of_ne, pow_one] using hden)
  refine ⟨⟨hd.1.2, hd'⟩, ?_⟩
  change _ * _ = _
  rw [hv]
  read_powers
  rw [hn, L.pow.pow_int]
  simp only [L.pow.pow_one, L.pow.pow_neg_one, pow_one, div_eq_mul_inv]
  ring

theorem rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision_holds_real :
    rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.HoldsForAllExponentsWithHeads rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.heads .real := by
  refine ⟨by simp [rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
    (hE monomialQuotientHead (by simp [rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.heads]) _ rfl)

theorem rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision_holds_complex :
    rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.HoldsForAllExponentsWithHeads rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
    (hE monomialQuotientHead (by simp [rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi03_03Rule022XPowerTimesLogOfLinearOverLinearRewritingWithGeometricDivision.heads]) _ rfl)

end OSR.Rubi
