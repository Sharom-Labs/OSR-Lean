module

public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-!
# Sums over the coefficients of a polynomial

RUBI writes `(x P)' + u P` and the solution `S` of `(x S)' + u S = P` as finite sums over the coefficients of `P`.
-/

namespace OSR.Toolkit

open OSR OSR.Heads Polynomial Finset

variable {α : Type} [Field α] [CharZero α] {E : HeadInterpretation α}

/-- The head `Sum[f, {i, 0, N - 1}]` as a sum over the natural numbers below `N`. -/
theorem finiteSum_head_eq_sum_range (hS : E.GivesMeaning finiteSum.sym finiteSumMeaning) {f : PartialFunction α} {b : α} (N : ℕ)
    (hb : b = N - 1) (g : ℕ → α) (h : ∀ i < N, f.dom i ∧ f.val i = g i) :
    E.bindDefined finiteSum.sym [f] [0, b] ∧ E.bind finiteSum.sym [f.val] [0, b] = ∑ i ∈ range N, g i := by
  have e : sumRange (0 : α) b = (range N).map Nat.castEmbedding := by
    have h1 := sumRange_cast (α := α) 0 ((N : ℚ) - 1)
    have h2 : ⌊(N : ℚ) - 1⌋ = (N : ℤ) - 1 := by
      rw [Int.floor_sub_one, Int.floor_natCast]
    rw [h2] at h1
    push_cast at h1
    rw [hb, h1]
    ext k
    simp only [mem_Icc, mem_map, mem_range, Nat.castEmbedding_apply]
    constructor
    · intro hk
      exact ⟨k.toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  refine ⟨(hS.2 _ _).2 ⟨⟨0, Int.cast_zero⟩, ⟨(N : ℚ) - 1, by rw [hb]; push_cast; rfl⟩, ?_⟩, (hS.1 _ _).trans ?_⟩
  · rw [e]
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_map.1 hk
    simpa using (h i (mem_range.1 hi)).1
  · change ∑ k ∈ sumRange (0 : α) b, f.val (k : α) = _
    rw [e, sum_map]
    exact sum_congr rfl fun i hi => by simpa using (h i (mem_range.1 hi)).2

omit [CharZero α] in
/-- `Σ (u + i + 1) cᵢ xⁱ = (u + 1) P(x) + x P'(x)`. -/
theorem sum_weighted_coefficients_eq_eval_add_derivative (p : α[X]) (u x : α) {N : ℕ} (hN : p.natDegree < N) :
    ∑ i ∈ range N, (u + i + 1) * p.coeff i * x ^ i = (u + 1) * p.eval x + x * p.derivative.eval x := by
  have h1 : (X * derivative p).eval x = ∑ i ∈ range N, (i : α) * p.coeff i * x ^ i := by
    rw [eval_eq_sum_range' (n := N)]
    · refine sum_congr rfl fun i _ => ?_
      rcases i with _ | i
      · simp
      · rw [coeff_X_mul, coeff_derivative]
        push_cast
        ring
    · refine lt_of_le_of_lt ?_ hN
      rcases eq_or_ne p.natDegree 0 with h | h
      · rw [eq_C_of_natDegree_eq_zero h]
        simp
      · exact (natDegree_mul_le.trans (add_le_add natDegree_X_le (natDegree_derivative_le p))).trans (by omega)
  rw [eval_mul, eval_X] at h1
  rw [h1, eval_eq_sum_range' hN, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The polynomial with the coefficients `cᵢ/(u + i + 1)`. -/
noncomputable def weightedPrimitive (p : α[X]) (u : α) : α[X] :=
  ∑ i ∈ range (p.natDegree + 1), C (p.coeff i * (u + i + 1)⁻¹) * X ^ i

omit [CharZero α] in
theorem weightedPrimitive_eval (p : α[X]) (u x : α) :
    (weightedPrimitive p u).eval x = ∑ i ∈ range (p.natDegree + 1), p.coeff i * x ^ i * (u + i + 1)⁻¹ := by
  rw [weightedPrimitive, eval_finsetSum]
  exact sum_congr rfl fun i _ => by rw [eval_mul, eval_C, eval_pow, eval_X]; ring

omit [CharZero α] in
/-- `S = Σ cᵢ xⁱ/(u + i + 1)` satisfies `(u + 1) S + x S' = P`. -/
theorem weightedPrimitive_spec (p : α[X]) (u x : α) (h : ∀ i ≤ p.natDegree, u + i + 1 ≠ 0) :
    (u + 1) * (weightedPrimitive p u).eval x + x * (weightedPrimitive p u).derivative.eval x = p.eval x := by
  have hc : ∀ i < p.natDegree + 1, (weightedPrimitive p u).coeff i = p.coeff i * (u + i + 1)⁻¹ := fun i hi => by
    simp only [weightedPrimitive, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_ite_eq, ite_eq_left (mem_range.2 hi)]
  have hd : (weightedPrimitive p u).natDegree < p.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hi))
  rw [← sum_weighted_coefficients_eq_eval_add_derivative _ u x hd, eval_eq_sum_range]
  refine sum_congr rfl fun i hi => ?_
  rw [hc i (mem_range.1 hi)]
  have := h i (Nat.lt_succ_iff.1 (mem_range.1 hi))
  field_simp

/-- The value of `Sum[Coeff[P, x, i] x^i/(u + i + 1), {i, 0, Expon[P, x]}]` as a polynomial `S` with
`(u + 1) S + x S' = P`. -/
theorem exists_polynomial_of_sum_coefficients_div (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hS : E.GivesMeaning finiteSum.sym finiteSumMeaning) {f : PartialFunction α} (hf : IsPolynomialFunction f) (u : α)
    (h : ∀ i ≤ (polynomialOfFunction f.val).natDegree, u + i + 1 ≠ 0) {F : α → PartialFunction α}
    (hF : ∀ v (i : ℕ), u + i + 1 ≠ 0 → (F v).dom i ∧
      (F v).val i = E.bind polynomialCoefficient.sym [f.val] [(i : α)] * v ^ i * (u + i + 1)⁻¹) :
    ∃ S : α[X], (∀ v, E.bindDefined finiteSum.sym [F v] [0, E.bind polynomialDegree.sym [f.val] []] ∧
        E.bind finiteSum.sym [(F v).val] [0, E.bind polynomialDegree.sym [f.val] []] = S.eval v) ∧
      ∀ v, (u + 1) * S.eval v + v * S.derivative.eval v = f.val v := by
  refine ⟨weightedPrimitive (polynomialOfFunction f.val) u, fun v => ?_, fun v => ?_⟩
  · rw [weightedPrimitive_eval]
    refine finiteSum_head_eq_sum_range hS _ (by rw [exponent_head_eq_natDegree hX]; push_cast; ring) _ fun i hi => ?_
    rw [← (coefficient_head_eq_polynomial_coeff hC hf i rfl).2]
    exact hF v i (h i (Nat.lt_succ_iff.1 hi))
  · rw [weightedPrimitive_spec _ _ _ h, polynomialOfFunction_eval hf]

/-- Every denominator of a defined sum `Sum[1/(u + i + 1), {i, 0, Expon[P, x]}]` is not 0. -/
theorem sum_denominators_ne_zero_of_finiteSum_defined (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (hS : E.GivesMeaning finiteSum.sym finiteSumMeaning)
    {f g : PartialFunction α} {u : α} (hg : ∀ i : α, g.dom i → u + i + 1 ≠ 0)
    (h : E.bindDefined finiteSum.sym [g] [0, E.bind polynomialDegree.sym [f.val] []]) :
    ∀ i ≤ (polynomialOfFunction f.val).natDegree, u + i + 1 ≠ 0 := fun i hi => by
  have h1 := ((hS.2 _ _).1 h).2.2 i
  rw [exponent_head_eq_natDegree hX, ← Int.cast_zero, ← Rat.cast_natCast, sumRange_cast] at h1
  simpa using hg _ (h1 (by simpa using hi))

/-- The sum of the terms `(u + i + 1) cᵢ xⁱ` below the leading term of `P`. -/
theorem finiteSum_weighted_terms_below_leading (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hS : E.GivesMeaning finiteSum.sym finiteSumMeaning) {f F : PartialFunction α} (hf : IsPolynomialFunction f) (u x b : α)
    (hb : b = E.bind polynomialDegree.sym [f.val] [] - 1)
    (hF : ∀ i : ℕ, F.dom i ∧ F.val i = (u + i + 1) * E.bind polynomialCoefficient.sym [f.val] [(i : α)] * x ^ i) :
    E.bindDefined finiteSum.sym [F] [0, b] ∧ E.bind finiteSum.sym [F.val] [0, b] =
      (u + 1) * f.val x + x * (polynomialOfFunction f.val).derivative.eval x -
        (u + (polynomialOfFunction f.val).natDegree + 1) * (polynomialOfFunction f.val).coeff (polynomialOfFunction f.val).natDegree * x ^ (polynomialOfFunction f.val).natDegree := by
  have h := finiteSum_head_eq_sum_range hS (f := F) (b := b) (polynomialOfFunction f.val).natDegree (by rw [hb, exponent_head_eq_natDegree hX])
    (fun i => (u + i + 1) * (polynomialOfFunction f.val).coeff i * x ^ i) fun i _ => by
      rw [← (coefficient_head_eq_polynomial_coeff hC hf i rfl).2]
      exact hF i
  refine ⟨h.1, h.2.trans ?_⟩
  have h1 := sum_weighted_coefficients_eq_eval_add_derivative (polynomialOfFunction f.val) u x (Nat.lt_succ_self _)
  rw [sum_range_succ, polynomialOfFunction_eval hf] at h1
  rw [← h1]
  ring

/-- The polynomial with the first `n` coefficients `c`. -/
noncomputable def ofCoeffs (c : ℕ → α) (n : ℕ) : α[X] := ∑ i ∈ range n, C (c i) * X ^ i

omit [CharZero α] in
theorem ofCoeffs_eval (c : ℕ → α) (n : ℕ) (x : α) : (ofCoeffs c n).eval x = ∑ i ∈ range n, c i * x ^ i := by
  rw [ofCoeffs, eval_finsetSum]
  exact sum_congr rfl fun i _ => by rw [eval_mul, eval_C, eval_pow, eval_X]

omit [CharZero α] in
theorem ofCoeffs_derivative (c : ℕ → α) (n : ℕ) (x : α) :
    x * (ofCoeffs c n).derivative.eval x = ∑ i ∈ range n, (i : α) * (c i * x ^ i) := by
  rw [ofCoeffs, derivative_sum, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases i with _ | i
  · simp
  · simp only [derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel]
    ring

omit [CharZero α] in
/-- A polynomial of degree less than `2 n` as `U(x) + xⁿ V(x)`, both with `n` coefficients. -/
theorem eval_eq_low_half_add_pow_mul_high_half (p : α[X]) {n : ℕ} (h : p.natDegree < n + n) (x : α) :
    p.eval x = (ofCoeffs p.coeff n).eval x + x ^ n * (ofCoeffs (fun i => p.coeff (n + i)) n).eval x := by
  rw [eval_eq_sum_range' h, sum_range_add, ofCoeffs_eval, ofCoeffs_eval, mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

end OSR.Toolkit
