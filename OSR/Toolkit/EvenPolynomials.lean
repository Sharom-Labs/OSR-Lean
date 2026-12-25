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
theorem eval_even_quartic {α : Type} [NontriviallyNormedField α] [CharZero α] {E : Ext α}
    (hC : E.Gives coefficient.sym coeffMeaning) {f g : PFun α} (hf : IsPoly f)
    (hg : ∀ x, (g.dom x ↔ f.dom (x ^ 2)) ∧ g.val x = f.val (x ^ 2)) (hn : (toPoly f.val).natDegree < 3) :
    (E.bindDefined coefficient.sym [g] [0] ∧ E.bindDefined coefficient.sym [g] [2] ∧ E.bindDefined coefficient.sym [g] [4]) ∧
      ∀ t, g.val t = E.bind coefficient.sym [g.val] [0] + E.bind coefficient.sym [g.val] [2] * t ^ 2 +
        E.bind coefficient.sym [g.val] [4] * t ^ 4 := by
  obtain ⟨p, hp⟩ := hf
  have ep : toPoly f.val = p := toPoly_eq fun v => (hp v).2
  rw [ep] at hn
  have hq : ∀ x, g.dom x ∧ g.val x = (expand α 2 p).eval x := fun x => by
    rw [expand_eval]; exact ⟨(hg x).1.2 (hp _).1, (hg x).2.trans (hp _).2⟩
  have eq : toPoly g.val = expand α 2 p := toPoly_eq fun v => (hq v).2
  have hG : IsPoly g := ⟨_, hq⟩
  have c0 := coeff_eq hC hG 0 Nat.cast_zero.symm
  have c2 := coeff_eq hC hG 2 (Nat.cast_ofNat (n := 2)).symm
  have c4 := coeff_eq hC hG 4 (Nat.cast_ofNat (n := 4)).symm
  refine ⟨⟨c0.1, c2.1, c4.1⟩, fun t => ?_⟩
  rw [c0.2, c2.2, c4.2, eq, (hq t).2, expand_eval, eval_eq_sum_range' hn]
  simp only [coeff_expand (two_pos : 0 < 2)]
  simp [Finset.sum_range_succ, ← pow_mul]

end OSR.Toolkit
