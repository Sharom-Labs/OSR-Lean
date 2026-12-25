module

public import OSR.Heads.Polynomial
import OSR.Toolkit.PolynomialReduction

@[expose] public section

/-!
# Quotient and remainder as polynomials

For rules in which the quotient and the remainder occur at more than one point, or under a derivative.
-/

namespace OSR.Toolkit

open OSR OSR.Heads Polynomial

/-- The quotient and the remainder are two polynomials `q` and `r` with `P = q D + r`. -/
theorem division_values {α : Type} [Field α] [CharZero α] {E : HeadInterpretation α} {f g : PartialFunction α}
    (hQ : E.GivesMeaning polynomialQuotient.sym polynomialQuotientMeaning) (hR : E.GivesMeaning polynomialRemainder.sym polynomialRemainderMeaning)
    (hf : IsPolynomialFunction f) (hg : IsPolynomialFunction g) (h0 : ∃ v, g.val v ≠ 0) :
    ∃ q r : α[X], (∀ t, E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
        E.bind polynomialQuotient.sym [f.val, g.val] [t] = q.eval t) ∧
      (∀ t, E.bindDefined polynomialRemainder.sym [f, g] [t] ∧
        E.bind polynomialRemainder.sym [f.val, g.val] [t] = r.eval t) ∧
      ∀ t, f.val t = q.eval t * g.val t + r.eval t := by
  have e : ∀ t, E.bind polynomialQuotient.sym [f.val, g.val] [t] = (polynomialOfFunction f.val / polynomialOfFunction g.val).eval t ∧
      E.bind polynomialRemainder.sym [f.val, g.val] [t] = (polynomialOfFunction f.val % polynomialOfFunction g.val).eval t :=
    fun _ => ⟨hQ.1 _ _, hR.1 _ _⟩
  refine ⟨_, _, fun t => ⟨(polynomial_division_identity hQ hR hf hg h0 t).1, (e t).1⟩, fun t => ⟨(polynomial_division_identity hQ hR hf hg h0 t).2.1, (e t).2⟩,
    fun t => ?_⟩
  rw [← (e t).1, ← (e t).2]
  exact (polynomial_division_identity hQ hR hf hg h0 t).2.2

end OSR.Toolkit
