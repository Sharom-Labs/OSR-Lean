module

public import OSR.Heads.MonomialBinomialDivision

@[expose] public section

/-! # Explicit formulas for the settled monomial binomial division heads -/

namespace OSR.MappingEvidence

open OSR.Heads OSR.Toolkit Finset

variable {K : Type} [Field K] [CharZero K] {E : HeadInterpretation K}

private theorem monomial_division_value {s : OpenMathSymbol} {f : K → K → K → ℤ → ℕ → K}
    (h : E.GivesMeaning s (monomialDivisionMeaning f)) (x a b : K) (m : ℤ) (d : ℕ) :
    E.head s [x, a, b, (m : K), (d : K)] = f x a b m d := by
  rw [(h _).1]
  change f x a b ((intValue? (m : K)).getD 0) ((intValue? (d : K)).getD 0).toNat = _
  rw [intValue?_intCast, ← Int.cast_natCast, intValue?_intCast]
  rfl

/-- Write the quotient as an explicit finite sum; `n = m / d` is Euclidean integer division. -/
theorem monomial_binomial_quotient_eq_sum
    (h : E.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (x a b : K) (m : ℤ) (d : ℕ) :
    let y := x ^ d
    let r := -a / b
    let go := fun n : ℕ => ∑ i ∈ range n, y ^ i * r ^ (n - 1 - i)
    E.head monomialQuotientSymbol [x, a, b, (m : K), (d : K)] =
      if d = 0 then 0 else x ^ (m % d) * ((match m / (d : ℤ) with
        | .ofNat n => go n
        | .negSucc k => -go (k + 1) / (y * r) ^ (k + 1)) / b) := by
  rw [monomial_division_value h, monomialBinomialQuotient]
  by_cases hd : d = 0
  · simp [hd, signedGeometricQuotient, geometricQuotient]
  simp only [hd, ite_false]
  cases m / (d : ℤ) <;> rfl

/-- The remainder is a monomial, or the original monomial when the degree is zero. -/
theorem monomial_binomial_remainder_eq_power
    (h : E.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder))
    (x a b : K) (m : ℤ) (d : ℕ) :
    E.head monomialRemainderSymbol [x, a, b, (m : K), (d : K)] =
      if d = 0 then x ^ m else x ^ (m % d) * (-a / b) ^ (m / d) := by
  rw [monomial_division_value h, monomialBinomialRemainder]
  by_cases hd : d = 0 <;> simp [hd]

/-- The head values reconstruct the fraction wherever both heads and the fraction have values. -/
theorem monomial_binomial_heads_division
    (hQ : E.GivesMeaning monomialQuotientSymbol (monomialDivisionMeaning monomialBinomialQuotient))
    (hR : E.GivesMeaning monomialRemainderSymbol (monomialDivisionMeaning monomialBinomialRemainder))
    {x a b : K} (m : ℤ) (d : ℕ) (hb : b ≠ 0) (hq : a + b * x ^ d ≠ 0)
    (hm : m < 0 → x ≠ 0 ∧ a ≠ 0) :
    E.head monomialQuotientSymbol [x, a, b, (m : K), (d : K)] +
      E.head monomialRemainderSymbol [x, a, b, (m : K), (d : K)] / (a + b * x ^ d) =
      x ^ m / (a + b * x ^ d) := by
  rw [monomial_division_value hQ, monomial_division_value hR]
  exact monomial_binomial_division m d hb hq hm

end OSR.MappingEvidence
