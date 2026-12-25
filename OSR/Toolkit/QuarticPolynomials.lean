module

public import OSR.Heads.Polynomial
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-!
# The value of a polynomial with degree at most 4

`eval_eq_coefficients_of_natDegree_lt_five` continues `eval_two` and `eval_eq_coefficients_of_natDegree_lt_four`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Polynomial Filter Topology

/-- A polynomial with degree at most 4. -/
theorem eval_eq_coefficients_of_natDegree_lt_five {α : Type} [NontriviallyNormedField α] [CharZero α] {E : HeadInterpretation α}
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) {f : PartialFunction α} (hf : IsPolynomialFunction f)
    (hn : (polynomialOfFunction f.val).natDegree < 5) (t : α) :
    f.val t = E.bind polynomialCoefficient.sym [f.val] [0] + E.bind polynomialCoefficient.sym [f.val] [1] * t +
      E.bind polynomialCoefficient.sym [f.val] [2] * t ^ 2 + E.bind polynomialCoefficient.sym [f.val] [3] * t ^ 3 +
      E.bind polynomialCoefficient.sym [f.val] [4] * t ^ 4 := by
  rw [(coefficient_head_eq_polynomial_coeff hC hf 0 Nat.cast_zero.symm).2, (coefficient_head_eq_polynomial_coeff hC hf 1 Nat.cast_one.symm).2,
    (coefficient_head_eq_polynomial_coeff hC hf 2 (Nat.cast_ofNat (n := 2)).symm).2,
    (coefficient_head_eq_polynomial_coeff hC hf 3 (Nat.cast_ofNat (n := 3)).symm).2,
    (coefficient_head_eq_polynomial_coeff hC hf 4 (Nat.cast_ofNat (n := 4)).symm).2, eval_coefficients hf hn]
  simp [Finset.sum_range_succ]

end OSR.Toolkit
