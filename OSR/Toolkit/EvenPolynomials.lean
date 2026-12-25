module

public import OSR.Heads.Polynomial
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Expand
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-!
# A polynomial in `x²`

`eval_even_quartic` gives `v(x²)` in terms of its coefficients as a function of `x`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Polynomial Filter Topology

/-- `v(x²)` for a polynomial `v` of degree at most 2, in terms of its coefficients as a function of `x`. -/
theorem eval_even_quartic {α : Type} [NontriviallyNormedField α] [CharZero α] {E : HeadInterpretation α}
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) {f g : PartialFunction α} (hf : IsPolynomialFunction f)
    (hg : ∀ x, (g.dom x ↔ f.dom (x ^ 2)) ∧ g.val x = f.val (x ^ 2)) (hn : (polynomialOfFunction f.val).natDegree < 3) :
    (E.bindDefined polynomialCoefficient.sym [g] [0] ∧ E.bindDefined polynomialCoefficient.sym [g] [2] ∧ E.bindDefined polynomialCoefficient.sym [g] [4]) ∧
      ∀ t, g.val t = E.bind polynomialCoefficient.sym [g.val] [0] + E.bind polynomialCoefficient.sym [g.val] [2] * t ^ 2 +
        E.bind polynomialCoefficient.sym [g.val] [4] * t ^ 4 := by
  obtain ⟨p, hp⟩ := hf
  have ep : polynomialOfFunction f.val = p := polynomialOfFunction_eq fun v => (hp v).2
  rw [ep] at hn
  have hq : ∀ x, g.dom x ∧ g.val x = (expand α 2 p).eval x := fun x => by
    rw [expand_eval]; exact ⟨(hg x).1.2 (hp _).1, (hg x).2.trans (hp _).2⟩
  have eq : polynomialOfFunction g.val = expand α 2 p := polynomialOfFunction_eq fun v => (hq v).2
  have hG : IsPolynomialFunction g := ⟨_, hq⟩
  have c0 := coefficient_head_eq_polynomial_coeff hC hG 0 Nat.cast_zero.symm
  have c2 := coefficient_head_eq_polynomial_coeff hC hG 2 (Nat.cast_ofNat (n := 2)).symm
  have c4 := coefficient_head_eq_polynomial_coeff hC hG 4 (Nat.cast_ofNat (n := 4)).symm
  refine ⟨⟨c0.1, c2.1, c4.1⟩, fun t => ?_⟩
  rw [c0.2, c2.2, c4.2, eq, (hq t).2, expand_eval, eval_eq_sum_range' hn]
  simp only [coeff_expand (two_pos : 0 < 2)]
  simp [Finset.sum_range_succ, ← pow_mul]

end OSR.Toolkit
