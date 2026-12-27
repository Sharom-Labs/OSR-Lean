module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
public import OSR.Toolkit.GeometricDivisionExpressions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Geometric division of the two affine numerator terms -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

/-- Divide both consecutive powers after distributing the affine numerator. -/
def rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision : CalculusRule :=
  { rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated with
    id := "integration.rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision"
    integrals := [("I1", .app2 .add
      (.app2 .mul (.var "c") (monomialBinomialExpansion (.var "x") (.var "a") (.var "b") (.var "m") 2))
      (.app2 .mul (.var "d") (monomialBinomialExpansion (.var "x") (.var "a") (.var "b")
        (.app2 .add (.var "m") (.int 1)) 2)))]
    offCutComplex := []
    description := "Separate the Laurent quotients and proper fractions of both numerator powers"
    conditions := [.int (.var "m"), .ne (.var "b") (.int 0),
      .or (.ge (.var "m") (.int 0)) (.ne (.var "a") (.int 0))] }

noncomputable def rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.heads : List HeadSemantics := [monomialQuotientHead, monomialRemainderHead]

private theorem rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : I.ext.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env hc t hd => ?_
  simp only [rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision, rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluated] at hc hd ⊢
  have hm := hc _ List.mem_cons_self
  have hb := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  read_powers at hm hb ha
  obtain ⟨M, hM⟩ := hm
  have hn := (I.toInt?_eq _ _).1 hM
  have hsrc := hd
  read_powers at hsrc
  simp only [toInt_neg_one, Option.some.injEq, exists_eq_left', Int.reduceLT, true_implies, L.pow.pow_two] at hsrc
  have hden := L.pow.ne_zero_of_ne_zero_or_powDefined_neg_one hsrc.2.2
  have hneg (h : M < 0) : t ≠ 0 ∧ env "a" ≠ 0 := by
    refine ⟨L.pow.ne_zero _ _ hsrc.1, ?_⟩
    rcases ha with (hp | he) | hz
    · exact False.elim (h.not_gt (L.lt_intCast 0 M (by simpa [← hn] using hp)))
    · exact False.elim (h.ne (Int.cast_injective (α := K) (show (M : K) = ((0 : ℤ) : K) by simpa [hn] using he)))
    · exact hz
  let ρ := Function.update env "x" t
  have ht : t ≠ 0 := L.pow.ne_zero _ _ hsrc.1
  obtain ⟨hd', hv⟩ := read_monomial_binomial_expansion (ρ := ρ) L.pow hQ hR
    (x := .var "x") (a := .var "a") (b := .var "b") (m := .var "m") 2
    trivial trivial trivial trivial (by simpa [ρ, evalWithPowers] using hn)
    (by simpa [ρ, evalWithPowers] using hb)
    (by simpa [ρ, evalWithPowers] using hneg)
    (by simpa [ρ, evalWithPowers] using hden)
  obtain ⟨hd'', hv'⟩ := read_monomial_binomial_expansion (ρ := ρ) L.pow hQ hR
    (x := .var "x") (a := .var "a") (b := .var "b") (m := .app2 .add (.var "m") (.int 1)) (M := M + 1) 2
    trivial trivial trivial ⟨trivial, trivial⟩ (by simp [ρ, evalWithPowers, hn])
    (by simpa [ρ, evalWithPowers] using hb)
    (fun h => by simpa [ρ, evalWithPowers] using hneg (show M < 0 by omega))
    (by simpa [ρ, evalWithPowers] using hden)
  refine ⟨⟨⟨trivial, hd'⟩, trivial, hd''⟩, ?_⟩
  change _ * _ + _ * _ = _
  rw [hv, hv']
  simp only [ρ]
  read_powers
  rw [hn, L.pow.pow_int]
  simp only [L.pow.pow_neg_one, L.pow.pow_two, zpow_add_one₀ ht, div_eq_mul_inv]
  ring

theorem rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision_holds_real :
    rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.heads .real := by
  refine ⟨by simp [rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
    (hE monomialQuotientHead (by simp [rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)

theorem rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision_holds_complex :
    rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
    (hE monomialQuotientHead (by simp [rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi01_01_02_08Rule008XPowerTimesLinearOverQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)

end OSR.Rubi
