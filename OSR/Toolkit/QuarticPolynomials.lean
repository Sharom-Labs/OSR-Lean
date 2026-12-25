module

public import OSR.Heads.Polynomial
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-!
# The value of a polynomial with degree at most 4

`eval_four` continues `eval_two` and `eval_three`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Polynomial Filter Topology

/-- A polynomial with degree at most 4. -/
theorem eval_four {α : Type} [NontriviallyNormedField α] [CharZero α] {E : Ext α}
    (hC : E.Gives coefficient.sym coeffMeaning) {f : PFun α} (hf : IsPoly f)
    (hn : (toPoly f.val).natDegree < 5) (t : α) :
    f.val t = E.bind coefficient.sym [f.val] [0] + E.bind coefficient.sym [f.val] [1] * t +
      E.bind coefficient.sym [f.val] [2] * t ^ 2 + E.bind coefficient.sym [f.val] [3] * t ^ 3 +
      E.bind coefficient.sym [f.val] [4] * t ^ 4 := by
  rw [(coeff_eq hC hf 0 Nat.cast_zero.symm).2, (coeff_eq hC hf 1 Nat.cast_one.symm).2,
    (coeff_eq hC hf 2 (Nat.cast_ofNat (n := 2)).symm).2,
    (coeff_eq hC hf 3 (Nat.cast_ofNat (n := 3)).symm).2,
    (coeff_eq hC hf 4 (Nat.cast_ofNat (n := 4)).symm).2, eval_coeffs hf hn]
  simp [Finset.sum_range_succ]

end OSR.Toolkit
