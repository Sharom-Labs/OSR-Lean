module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.GeometricDivisionExpressions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Geometric division with the fractional power kept intact -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

/-- Split off the finite geometric quotient and leave the original weight untouched. -/
def rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision : CalculusRule :=
  { rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated with
    id := "integration.rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision"
    integrals := [("I1", .app2 .mul (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1)))
      (monomialBinomialExpansion (.var "x") (.var "c") (.var "d") (.var "m") 2))]
    offCutComplex := []
    description := "Separate the finite Laurent quotient and proper fraction of the monomial over the binomial"
    conditions := [.int (.var "m"), .ne (.var "d") (.int 0),
      .or (.ge (.var "m") (.int 0)) (.ne (.var "c") (.int 0))] }

noncomputable def rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads : List HeadSemantics := [monomialQuotientHead, monomialRemainderHead]

private theorem rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : I.ext.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env hc t hd => ?_
  simp only [rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision, rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated] at hc hd ⊢
  have hm := hc _ List.mem_cons_self
  have hb := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  read_powers at hm hb ha
  obtain ⟨M, hM⟩ := hm
  have hn := (I.toInt?_eq _ _).1 hM
  have hsrc := hd
  read_powers at hsrc
  simp only [toInt_neg_one, Option.some.injEq, exists_eq_left', Int.reduceLT, true_implies, L.pow.pow_two] at hsrc
  have hp := L.pow.ne_zero_of_ne_zero_or_powDefined_neg_one hsrc.2.2
  have hden := right_ne_zero_of_mul hp
  have hfrac := left_ne_zero_of_mul hp
  have hneg (h : M < 0) : t ≠ 0 ∧ env "c" ≠ 0 := by
    refine ⟨L.pow.ne_zero _ _ hsrc.1, ?_⟩
    rcases ha with (hp | he) | hz
    · exact False.elim (h.not_gt (L.lt_intCast 0 M (by simpa [← hn] using hp)))
    · exact False.elim (h.ne (Int.cast_injective (α := K) (show (M : K) = ((0 : ℤ) : K) by simpa [hn] using he)))
    · exact hz
  obtain ⟨hd', hv⟩ := read_monomial_binomial_expansion (ρ := Function.update env "x" t) L.pow hQ hR
    (x := .var "x") (a := .var "c") (b := .var "d") (m := .var "m") 2
    trivial trivial trivial trivial (by simpa [evalWithPowers, Function.update_of_ne] using hn)
    (by simpa [evalWithPowers, Function.update_of_ne] using hb)
    (by simpa [evalWithPowers, Function.update_of_ne] using hneg)
    (by simpa [evalWithPowers, Function.update_of_ne, pow_one] using hden)
  have hw : DefinedWithPowers I P (Function.update env "x" t) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.int (-1))) := by
    refine ⟨hd.2.1.1, trivial, .inr ?_⟩
    read_powers
    apply L.pow.defined_neg_one
    simpa only [L.pow.pow_two] using hfrac
  refine ⟨⟨hw, hd'⟩, ?_⟩
  change _ * _ = _
  rw [hv]
  read_powers
  rw [hn, L.pow.pow_int]
  simp only [L.pow.pow_two, L.pow.pow_neg_one, div_eq_mul_inv, mul_inv_rev]
  ring

theorem rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_real :
    rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads .real := by
  refine ⟨by simp [rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
    (hE monomialQuotientHead (by simp [rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)

theorem rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_complex :
    rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
    (hE monomialQuotientHead (by simp [rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)

/-- Split off the finite geometric quotient and leave the original weight untouched. -/
def rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision : CalculusRule :=
  { rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated with
    id := "integration.rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision"
    integrals := [("I1", .app2 .mul (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1)))
      (monomialBinomialExpansion (.var "x") (.var "c") (.var "d") (.var "m") 2))]
    offCutComplex := []
    description := "Separate the finite Laurent quotient and proper fraction of the monomial over the binomial"
    conditions := [.int (.var "m"), .ne (.var "d") (.int 0),
      .or (.ge (.var "m") (.int 0)) (.ne (.var "c") (.int 0))] }

noncomputable def rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads : List HeadSemantics := [monomialQuotientHead, monomialRemainderHead]

private theorem rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P)
    (hQ : I.ext.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : I.ext.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.HoldsAwayFromExcludedPointsWithPowers I P := by
  unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers CalculusRule.HoldsForIntegrandWithPowers
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env hc t hd => ?_
  simp only [rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision, rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated] at hc hd ⊢
  have hm := hc _ List.mem_cons_self
  have hb := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  read_powers at hm hb ha
  obtain ⟨M, hM⟩ := hm
  have hn := (I.toInt?_eq _ _).1 hM
  have hsrc := hd
  read_powers at hsrc
  simp only [toInt_neg_one, Option.some.injEq, exists_eq_left', Int.reduceLT, true_implies, L.pow.pow_two] at hsrc
  have hp := L.pow.ne_zero_of_ne_zero_or_powDefined_neg_one hsrc.2.2
  have hden := right_ne_zero_of_mul hp
  have hfrac := left_ne_zero_of_mul hp
  have hneg (h : M < 0) : t ≠ 0 ∧ env "c" ≠ 0 := by
    refine ⟨L.pow.ne_zero _ _ hsrc.1, ?_⟩
    rcases ha with (hp | he) | hz
    · exact False.elim (h.not_gt (L.lt_intCast 0 M (by simpa [← hn] using hp)))
    · exact False.elim (h.ne (Int.cast_injective (α := K) (show (M : K) = ((0 : ℤ) : K) by simpa [hn] using he)))
    · exact hz
  obtain ⟨hd', hv⟩ := read_monomial_binomial_expansion (ρ := Function.update env "x" t) L.pow hQ hR
    (x := .var "x") (a := .var "c") (b := .var "d") (m := .var "m") 2
    trivial trivial trivial trivial (by simpa [evalWithPowers, Function.update_of_ne] using hn)
    (by simpa [evalWithPowers, Function.update_of_ne] using hb)
    (by simpa [evalWithPowers, Function.update_of_ne] using hneg)
    (by simpa [evalWithPowers, Function.update_of_ne, pow_one] using hden)
  have hw : DefinedWithPowers I P (Function.update env "x" t) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))) (.int (-1))) := by
    refine ⟨hd.2.1.1, trivial, .inr ?_⟩
    read_powers
    apply L.pow.defined_neg_one
    simpa only [L.pow.pow_two] using hfrac
  refine ⟨⟨hw, hd'⟩, ?_⟩
  change _ * _ = _
  rw [hv]
  read_powers
  rw [hn, L.pow.pow_int]
  simp only [L.pow.pow_two, L.pow.pow_neg_one, div_eq_mul_inv, mul_inv_rev]
  ring

theorem rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_real :
    rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads .real := by
  refine ⟨by simp [rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
    (hE monomialQuotientHead (by simp [rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)

theorem rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_complex :
    rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads, AllHeadsHaveMeaning, monomialQuotientHead, monomialRemainderHead, monomialQuotientSymbol, monomialRemainderSymbol], fun E hE => ?_⟩
  exact rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
    (hE monomialQuotientHead (by simp [rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)
    (hE monomialRemainderHead (by simp [rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluatedWithGeometricDivision.heads]) _ rfl)

end OSR.Rubi
