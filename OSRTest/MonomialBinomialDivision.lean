module

import OSR.MappingEvidence.MonomialBinomialDivision

/-! # Worked and must-fail tests of the monomial binomial division heads -/

namespace OSRTest.MonomialBinomialDivision

open OSR OSR.Heads OSR.MappingEvidence OSR.Toolkit

variable {E : HeadInterpretation ℝ}

private theorem values (hQ : E.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : E.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder))
    (x a b : ℝ) (m : ℤ) (d : ℕ) (hb : b ≠ 0) (hn : m < 0 → x ≠ 0 ∧ a ≠ 0) :
    E.headDefined monomialQuotientSymbol [x, a, b, (m : ℝ), (d : ℝ)] ∧
    E.headDefined monomialRemainderSymbol [x, a, b, (m : ℝ), (d : ℝ)] :=
  ⟨(hQ _).2.2 ⟨m, d, rfl, rfl, hb, hn⟩, (hR _).2.2 ⟨m, d, rfl, rfl, hb, hn⟩⟩

-- The negative order uses Laurent powers: 1/(x²(1+x)) = (1-x)/x² + 1/(1+x) at x = 2.
example (hQ : E.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : E.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    E.headDefined monomialQuotientSymbol [2, 1, 1, -2, 1] ∧
    E.headDefined monomialRemainderSymbol [2, 1, 1, -2, 1] ∧
    E.head monomialQuotientSymbol [2, 1, 1, -2, 1] = -(1/4) ∧
    E.head monomialRemainderSymbol [2, 1, 1, -2, 1] = 1 := by
  have hd := values hQ hR 2 1 1 (-2) 1 one_ne_zero (fun _ => ⟨by norm_num, one_ne_zero⟩)
  have hq := monomial_binomial_quotient_eq_sum hQ 2 1 1 (-2) 1
  have hr := monomial_binomial_remainder_eq_power hR 2 1 1 (-2) 1
  norm_num at hd hr
  refine ⟨hd.1, hd.2, ?_, hr⟩
  norm_num [Finset.sum_range_succ, Int.ediv_one] at hq
  rw [show (-2 : ℤ) = Int.negSucc 1 from rfl] at hq
  norm_num [Finset.sum_range_succ] at hq
  exact hq

-- Degree zero leaves the original monomial in the remainder, even at negative order.
example (hQ : E.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : E.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    E.headDefined monomialQuotientSymbol [2, 1, 1, -2, 0] ∧
    E.headDefined monomialRemainderSymbol [2, 1, 1, -2, 0] ∧
    E.head monomialQuotientSymbol [2, 1, 1, -2, 0] = 0 ∧
    E.head monomialRemainderSymbol [2, 1, 1, -2, 0] = 1/4 := by
  have hd := values hQ hR 2 1 1 (-2) 0 one_ne_zero (fun _ => ⟨by norm_num, one_ne_zero⟩)
  have hq := monomial_binomial_quotient_eq_sum hQ 2 1 1 (-2) 0
  have hr := monomial_binomial_remainder_eq_power hR 2 1 1 (-2) 0
  norm_num at hd hq hr
  exact ⟨hd.1, hd.2, hq, hr⟩

-- The quotient of x² by x² is 1 with remainder 0; the heads have these values even at x = 0.
example (hQ : E.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : E.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    E.headDefined monomialQuotientSymbol [0, 0, 1, 2, 2] ∧
    E.headDefined monomialRemainderSymbol [0, 0, 1, 2, 2] ∧
    E.head monomialQuotientSymbol [0, 0, 1, 2, 2] = 1 ∧
    E.head monomialRemainderSymbol [0, 0, 1, 2, 2] = 0 := by
  have hd := values hQ hR 0 0 1 2 2 one_ne_zero (by omega)
  have hq := monomial_binomial_quotient_eq_sum hQ 0 0 1 2 2
  have hr := monomial_binomial_remainder_eq_power hR 0 0 1 2 2
  norm_num [Finset.sum_range_succ] at hd hq hr
  exact ⟨hd.1, hd.2, hq, hr⟩

-- The heads keep the Laurent-domain conditions even at degree zero.
example (hQ : E.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : E.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    ¬ E.headDefined monomialQuotientSymbol [0, 1, 1, -1, 0] ∧
    ¬ E.headDefined monomialRemainderSymbol [1, 0, 1, -1, 0] := by
  constructor
  · intro hx
    obtain ⟨m, d, hm, hd, hb, hn⟩ := (hQ _).2.1 hx
    have he : m = -1 := Int.cast_injective (α := ℝ) (show (m : ℝ) = ((-1 : ℤ) : ℝ) by simpa using hm)
    exact (hn (by omega)).1 rfl
  · intro hx
    obtain ⟨m, d, hm, hd, hb, hn⟩ := (hR _).2.1 hx
    have he : m = -1 := Int.cast_injective (α := ℝ) (show (m : ℝ) = ((-1 : ℤ) : ℝ) by simpa using hm)
    exact (hn (by omega)).2 rfl

-- A negative degree is not a natural degree.
example (hQ : E.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient)) :
    ¬ E.headDefined monomialQuotientSymbol [2, 1, 1, 3, -1] := by
  intro hx
  obtain ⟨m, d, hm, hd, hb, hn⟩ := (hQ _).2.1 hx
  have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [hd] at h0
  norm_num at h0

-- The binomial must have nonzero coefficient b.
example (hR : E.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    ¬ E.headDefined monomialRemainderSymbol [2, 1, 0, 3, 2] := by
  intro hx
  obtain ⟨m, d, hm, hd, hb, hn⟩ := (hR _).2.1 hx
  exact hb rfl

-- Complex inputs use the same signed powers, without a choice of root or branch.
example {E : HeadInterpretation ℂ}
    (hQ : E.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : E.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder)) :
    E.head monomialQuotientSymbol [Complex.I, 1, 1, 2, 1] = Complex.I - 1 ∧
    E.head monomialRemainderSymbol [Complex.I, 1, 1, 2, 1] = 1 := by
  have hq := monomial_binomial_quotient_eq_sum hQ Complex.I 1 1 2 1
  have hr := monomial_binomial_remainder_eq_power hR Complex.I 1 1 2 1
  norm_num [Finset.sum_range_succ, Int.ediv_one, sub_eq_add_neg, add_comm] at hq hr ⊢
  exact ⟨hq, hr⟩

end OSRTest.MonomialBinomialDivision
