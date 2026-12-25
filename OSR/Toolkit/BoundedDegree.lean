module

public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Algebra.CharZero.Infinite
import OSR.Toolkit.PolynomialDivisionValues

@[expose] public section

/-!
# Polynomials with a bounded degree

RUBI's `Expon[0, x]` has no value, so the statement "the degree is less than `n`" leaves out the polynomial 0. A
condition that also admits constants does not. The remainder of a division has a degree below that of the divisor.
-/

namespace OSR.Toolkit

open OSR OSR.Heads

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : FractionalPower.PowerExt I}

/-- The degree of a polynomial that has a degree less than `n` or is constant. -/
theorem natDegree_lt_of_constant (L : PolyLaws I P) (hX : I.ext.Gives exponent.sym exponMeaning)
    (hK : I.ext.Gives constant.sym constantMeaning) {f : PFun 𝕜} {n : ℕ} (hn : n ≠ 0)
    (h : I.lt (I.ext.bind exponent.sym [f.val] []) n ∨ I.ext.pred constant.sym [f] []) :
    (toPoly f.val).natDegree < n := by
  rcases h with h | h
  · rw [expon_eq hX] at h
    exact L.lt_natCast _ _ h
  · have h1 := (hK _ _).1 h
    rw [toPoly_eq (p := Polynomial.C (f.val 0)) fun v => by rw [Polynomial.eval_C]; exact (h1 v 0).2,
      Polynomial.natDegree_C]
    exact Nat.pos_of_ne_zero hn

/-- The remainder in a division by a polynomial `d` of positive degree, with the bound for its degree. -/
theorem division_values_lt {α : Type} [Field α] [CharZero α] {E : Ext α} {f g : PFun α}
    (hQ : E.Gives polynomialQuotient.sym quotientMeaning) (hR : E.Gives polynomialRemainder.sym remainderMeaning)
    (hf : IsPoly f) (hg : IsPoly g) {d : Polynomial α} (hd : ∀ v, g.val v = d.eval v) (h0 : d.natDegree ≠ 0) :
    ∃ q r : Polynomial α, (∀ t, E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
        E.bind polynomialQuotient.sym [f.val, g.val] [t] = q.eval t) ∧
      (∀ t, E.bindDefined polynomialRemainder.sym [f, g] [t] ∧
        E.bind polynomialRemainder.sym [f.val, g.val] [t] = r.eval t) ∧
      (∀ t, f.val t = q.eval t * g.val t + r.eval t) ∧ r.natDegree < d.natDegree := by
  have h1 : ∃ v, g.val v ≠ 0 := by
    by_contra h
    push_neg at h
    have : d = 0 := Polynomial.funext fun v => by rw [← hd, h v, Polynomial.eval_zero]
    exact h0 (by rw [this, Polynomial.natDegree_zero])
  obtain ⟨q, r, h2, h3, h4⟩ := division_values hQ hR hf hg h1
  refine ⟨q, r, h2, h3, h4, ?_⟩
  have e : r = toPoly f.val % d := Polynomial.funext fun t => by
    rw [← (h3 t).2, ← toPoly_eq hd]
    exact hR.1 _ _
  rw [e]
  exact Polynomial.natDegree_mod_lt _ h0

/-- The degree of `a + b xⁿ + c x²ⁿ`. -/
theorem trinomial_natDegree {α : Type} [Field α] (a b : α) {c : α} (hc : c ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X ^ n + Polynomial.C c * Polynomial.X ^ (n + n)).natDegree = n + n := by
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_C_mul_X_pow _ _ hc]
  rw [Polynomial.natDegree_C_mul_X_pow _ _ hc]
  refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
  · rw [Polynomial.natDegree_C]
    omega
  · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

end OSR.Toolkit
