module

public import OSR.HeadSemantics
public import OSR.Toolkit.GeometricDivision

@[expose] public section

/-! # The Laurent quotient and monomial remainder of binomial division -/

namespace OSR.Heads

open OSR.Toolkit

noncomputable def monomialDivisionMeaning {K : Type} [Field K]
    (f : K → K → K → ℤ → ℕ → K) : HeadMeaning K :=
  .point (fun vs => match vs with
    | [x, a, b, m, d] => f x a b ((intValue? m).getD 0) ((intValue? d).getD 0).toNat
    | _ => 0)
    (fun vs => match vs with
    | [x, a, b, m, d] => ∃ M : ℤ, ∃ D : ℕ, (M : K) = m ∧ (D : K) = d ∧ b ≠ 0 ∧
        (M < 0 → x ≠ 0 ∧ a ≠ 0)
    | _ => False)

def monomialQuotientSymbol : OpenMathSymbol := ⟨"osr1", "monomial_binomial_quotient"⟩
def monomialRemainderSymbol : OpenMathSymbol := ⟨"osr1", "monomial_binomial_remainder"⟩

/-- The finite Laurent-polynomial quotient of `xᵐ` by `a + b xᵈ`. -/
noncomputable def monomialQuotientHead : HeadSemantics :=
  { sym := monomialQuotientSymbol
    real := some (monomialDivisionMeaning monomialBinomialQuotient)
    complex := some (monomialDivisionMeaning monomialBinomialQuotient) }

/-- The monomial remainder of `xᵐ` after that division. -/
noncomputable def monomialRemainderHead : HeadSemantics :=
  { sym := monomialRemainderSymbol
    real := some (monomialDivisionMeaning monomialBinomialRemainder)
    complex := some (monomialDivisionMeaning monomialBinomialRemainder) }

end OSR.Heads
