module

public import Mathlib.Algebra.Polynomial.Derivative
import OSR.Toolkit.PolynomialSums

@[expose] public section

/-!
# The two sums of the reduction for `P(x) (a + b xⁿ + c x²ⁿ)ᵖ`

With `n = N` and `P` of degree less than `2 n`, RUBI raises the exponent `p` by one. Its result has a sum over the
coefficients of `P`, and so has the new integrand. The lemma is the relation between the two sums and `P`.
-/

namespace OSR.Toolkit

open Polynomial Finset

variable {α : Type} [Field α]

/-- Term `i` of the sum in the result. -/
def trinomialTerm (T : α[X]) (N : ℕ) (a b c v : α) (i : ℕ) : α :=
  ((b ^ 2 + -1 * 2 * a * c) * T.coeff i + -1 * a * b * T.coeff (N + i)) * v ^ i +
    c * (b * T.coeff i + -1 * 2 * a * T.coeff (N + i)) * v ^ (N + i)

/-- Term `i` of the sum in the new integrand. -/
def trinomialResidualTerm (T : α[X]) (N : ℕ) (a b c p v : α) (i : ℕ) : α :=
  ((b ^ 2 * (N * (p + 1) + i + 1) + -1 * 2 * a * c * (2 * N * (p + 1) + i + 1)) * T.coeff i +
      -1 * a * b * (i + 1) * T.coeff (N + i)) * v ^ i +
    c * (N * (2 * p + 3) + i + 1) * (b * T.coeff i + -1 * 2 * a * T.coeff (N + i)) * v ^ (N + i)

/-- The first sum is a polynomial `W`, and `D[-x W Y^(p + 1)] + Y^(p + 1) S = a n (p + 1) (b² - 4 a c) P Y^p`, where
`S` is the second sum and `Y = a + b xⁿ + c x²ⁿ`, here divided by `Y^p`. -/
theorem exists_polynomial_trinomialTerm_sum_identity (T : α[X]) {N : ℕ} (hN : N ≠ 0) (h : T.natDegree < N + N) (a b c p : α) :
    ∃ W : α[X], (∀ v, ∑ i ∈ range N, trinomialTerm T N a b c v i = W.eval v) ∧
      ∀ x, a * N * (p + 1) * (b ^ 2 + -1 * 4 * a * c) * T.eval x =
        (a + b * x ^ N + c * (x ^ N) ^ 2) * ∑ i ∈ range N, trinomialResidualTerm T N a b c p x i -
          (a + b * x ^ N + c * (x ^ N) ^ 2) * (W.eval x + x * W.derivative.eval x) -
            (p + 1) * N * (b * x ^ N + 2 * c * (x ^ N) ^ 2) * W.eval x := by
  set U := ofCoeffs T.coeff N with hU
  set V := ofCoeffs (fun i => T.coeff (N + i)) N with hV
  refine ⟨C (b ^ 2 + -1 * 2 * a * c) * U + C (-1 * a * b) * V + C c * X ^ N * (C b * U + C (-1 * 2 * a) * V),
    fun v => ?_, fun x => ?_⟩
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, hU, hV, ofCoeffs_eval, mul_sum, mul_add, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [trinomialTerm, pow_add]
    ring
  · have e : ∑ i ∈ range N, trinomialResidualTerm T N a b c p x i =
        (b ^ 2 * (N * (p + 1) + 1) + -1 * 2 * a * c * (2 * N * (p + 1) + 1)) * U.eval x +
          (b ^ 2 + -1 * 2 * a * c) * (x * U.derivative.eval x) + -1 * a * b * (V.eval x + x * V.derivative.eval x) +
          c * x ^ N * ((N * (2 * p + 3) + 1) * (b * U.eval x + -1 * 2 * a * V.eval x) +
            (b * (x * U.derivative.eval x) + -1 * 2 * a * (x * V.derivative.eval x))) := by
      simp only [hU, hV, ofCoeffs_eval, ofCoeffs_derivative, mul_sum, mul_add, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [trinomialResidualTerm, pow_add]
      ring
    have hx : x * (N * x ^ (N - 1)) = N * x ^ N := by
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
      rw [Nat.succ_sub_one, pow_succ]
      ring
    rw [e, eval_eq_low_half_add_pow_mul_high_half T h x, ← hU, ← hV]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, eval_add, eval_mul, eval_C, eval_pow,
      eval_X, zero_mul, zero_add]
    generalize U.eval x = u, V.eval x = w, U.derivative.eval x = u', V.derivative.eval x = w'
    linear_combination (a + b * x ^ N + c * (x ^ N) ^ 2) * c * (b * u + -1 * 2 * a * w) * hx

end OSR.Toolkit
