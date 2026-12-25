module

public import Mathlib.Algebra.Polynomial.Expand
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Algebra.CharZero.Infinite
import OSR.Toolkit.PolynomialReduction

@[expose] public section

/-!
# Division of a polynomial in `x²` by `a + b x² + c x⁴`

The quotient and the remainder are polynomials in `x²`, so the remainder is `r₀ + r₂ x²`.
-/

namespace OSR.Toolkit

open OSR OSR.Heads Polynomial

variable {α : Type} [Field α] [CharZero α] {E : HeadInterpretation α} {f g : PartialFunction α}

omit [CharZero α] in
theorem expand_mod (p d : α[X]) (hd : d ≠ 0) :
    expand α 2 p % expand α 2 d = expand α 2 (p % d) := by
  have h : expand α 2 p = expand α 2 (p % d) + expand α 2 d * expand α 2 (p / d) := by
    rw [← map_mul, ← map_add, EuclideanDomain.mod_add_div]
  have h0 : expand α 2 d ≠ 0 := (expand_ne_zero (by decide)).2 hd
  rw [h, Polynomial.add_mod, EuclideanDomain.mod_eq_zero.2 (dvd_mul_right _ _), add_zero,
    Polynomial.mod_eq_self_iff h0]
  by_cases hr : p % d = 0
  · rw [hr, map_zero, degree_zero]
    exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 h0)
  · have := natDegree_lt_natDegree hr (EuclideanDomain.mod_lt p hd)
    exact degree_lt_degree (by rw [natDegree_expand, natDegree_expand]; omega)

/-- **Division by `a + b x² + c x⁴`** of a polynomial in `x²`. -/
theorem division_even (hQ : E.GivesMeaning polynomialQuotient.sym polynomialQuotientMeaning)
    (hR : E.GivesMeaning polynomialRemainder.sym polynomialRemainderMeaning) {p : α[X]}
    (hf : ∀ v, f.dom v ∧ f.val v = p.eval (v ^ 2)) (a b c : α)
    (hg : ∀ v, g.dom v ∧ g.val v = a + b * v ^ 2 + c * v ^ 4) (h0 : ∃ v, g.val v ≠ 0) :
    ∃ (q : α → α) (r0 r2 : α),
      (∀ t, E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
        E.bind polynomialQuotient.sym [f.val, g.val] [t] = q t) ∧
      (∀ t, E.bindDefined polynomialRemainder.sym [f, g] [t] ∧
        E.bind polynomialRemainder.sym [f.val, g.val] [t] = r0 + r2 * t ^ 2) ∧
      ∀ t, f.val t = q t * g.val t + (r0 + r2 * t ^ 2) := by
  have e : ∀ v, g.val v = (expand α 2 (C a + C b * X + C c * X ^ 2 : α[X])).eval v :=
    fun v => by rw [(hg v).2, expand_eval]; simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring
  have e' : ∀ v, f.val v = (expand α 2 p).eval v := fun v => by rw [(hf v).2, expand_eval]
  have hg' : IsPolynomialFunction g := ⟨_, fun v => ⟨(hg v).1, e v⟩⟩
  have hf' : IsPolynomialFunction f := ⟨_, fun v => ⟨(hf v).1, e' v⟩⟩
  have h1 : (C a + C b * X + C c * X ^ 2 : α[X]) ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := h0
    exact hv (by rw [e, h, map_zero, eval_zero])
  have hd := polynomial_division_identity hQ hR hf' hg' h0
  have hr : ∀ t, E.bind polynomialRemainder.sym [f.val, g.val] [t] =
      (p % (C a + C b * X + C c * X ^ 2)).coeff 0 +
        (p % (C a + C b * X + C c * X ^ 2)).coeff 1 * t ^ 2 := by
    intro t
    rw [hR.1]
    change (polynomialOfFunction f.val % polynomialOfFunction g.val).eval t = _
    rw [polynomialOfFunction_eq e, polynomialOfFunction_eq e', expand_mod _ _ h1, expand_eval,
      eval_eq_sum_range' (natDegree_mod_lt (n := 2) h1 (by decide) (by compute_degree))]
    simp [Finset.sum_range_succ]
  refine ⟨fun t => E.bind polynomialQuotient.sym [f.val, g.val] [t], _, _,
    fun t => ⟨(hd t).1, rfl⟩, fun t => ⟨(hd t).2.1, hr t⟩, fun t => ?_⟩
  rw [(hd t).2.2, hr t]

omit [CharZero α] in
/-- An even natural number, read as an integer. -/
theorem toInt_two_mul (I : FieldInterpretation α) (k : ℕ) : I.toInt? (2 * (k : α)) = some (2 * (k : ℤ)) :=
  (I.toInt?_eq _ _).2 (by push_cast; rfl)

/-- The coefficients of a polynomial function `r₀ + r₂ x²`. -/
theorem coefficient_head_of_add_mul_sq (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) {r0 r2 : α}
    (hf : ∀ v, f.dom v ∧ f.val v = r0 + r2 * v ^ 2) :
    (E.bindDefined polynomialCoefficient.sym [f] [0] ∧ E.bind polynomialCoefficient.sym [f.val] [0] = r0) ∧
      (E.bindDefined polynomialCoefficient.sym [f] [2] ∧ E.bind polynomialCoefficient.sym [f.val] [2] = r2) := by
  have h : ∀ v, f.val v = (C r0 + C r2 * X ^ 2 : α[X]).eval v := fun v => by simp [(hf v).2]
  have h1 : IsPolynomialFunction f := ⟨_, fun v => ⟨(hf v).1, h v⟩⟩
  have h2 := coefficient_head_eq_polynomial_coeff hC h1 0 Nat.cast_zero.symm
  have h3 := coefficient_head_eq_polynomial_coeff hC h1 2 (Nat.cast_ofNat (n := 2)).symm
  rw [polynomialOfFunction_eq h] at h2 h3
  exact ⟨by simpa using h2, by simpa [coeff_X, coeff_C] using h3⟩

/-- A natural number, from the tests that `p` is an integer greater than `-1`. -/
theorem exists_natCast_eq_of_int_of_neg_one_lt {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : FractionalPower.PowerExtension I} (L : PolynomialLawsNearPoint I P) {p : 𝕜} (h : ∃ k : ℤ, p = k)
    (h0 : I.lt (-1) p) : ∃ k : ℕ, p = k := by
  obtain ⟨k, rfl⟩ := h
  have hp : -1 < k := L.lt_intCast (-1) k (by simpa using h0)
  refine ⟨k.toNat, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]

/-- **Division by `a + b x²`** of a polynomial in `x²`: the remainder is a constant. -/
theorem division_even_linear (hQ : E.GivesMeaning polynomialQuotient.sym polynomialQuotientMeaning)
    (hR : E.GivesMeaning polynomialRemainder.sym polynomialRemainderMeaning) {p : α[X]}
    (hf : ∀ v, f.dom v ∧ f.val v = p.eval (v ^ 2)) (a b : α)
    (hg : ∀ v, g.dom v ∧ g.val v = a + b * v ^ 2) (h0 : ∃ v, g.val v ≠ 0) :
    ∃ (q : α → α) (r : α),
      (∀ t, E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
        E.bind polynomialQuotient.sym [f.val, g.val] [t] = q t) ∧
      (∀ t, E.bindDefined polynomialRemainder.sym [f, g] [t] ∧
        E.bind polynomialRemainder.sym [f.val, g.val] [t] = r) ∧
      ∀ t, f.val t = q t * g.val t + r := by
  have e : ∀ v, g.val v = (expand α 2 (C a + C b * X : α[X])).eval v :=
    fun v => by rw [(hg v).2, expand_eval]; simp only [eval_add, eval_mul, eval_C, eval_X]
  have e' : ∀ v, f.val v = (expand α 2 p).eval v := fun v => by rw [(hf v).2, expand_eval]
  have hg' : IsPolynomialFunction g := ⟨_, fun v => ⟨(hg v).1, e v⟩⟩
  have hf' : IsPolynomialFunction f := ⟨_, fun v => ⟨(hf v).1, e' v⟩⟩
  have h1 : (C a + C b * X : α[X]) ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := h0
    exact hv (by rw [e, h, map_zero, eval_zero])
  have hd := polynomial_division_identity hQ hR hf' hg' h0
  have hr : ∀ t, E.bind polynomialRemainder.sym [f.val, g.val] [t] =
      (p % (C a + C b * X)).coeff 0 := by
    intro t
    rw [hR.1]
    change (polynomialOfFunction f.val % polynomialOfFunction g.val).eval t = _
    rw [polynomialOfFunction_eq e, polynomialOfFunction_eq e', expand_mod _ _ h1, expand_eval,
      eval_eq_sum_range' (natDegree_mod_lt (n := 1) h1 (by decide) (by compute_degree))]
    simp
  refine ⟨fun t => E.bind polynomialQuotient.sym [f.val, g.val] [t], _,
    fun t => ⟨(hd t).1, rfl⟩, fun t => ⟨(hd t).2.1, hr t⟩, fun t => ?_⟩
  rw [(hd t).2.2, hr t]

/-- An even natural number, from the tests that `m / 2` is a positive integer. -/
theorem even_natural {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : FractionalPower.PowerExtension I} (L : PolynomialLawsNearPoint I P) {m : 𝕜} (h : ∃ k : ℤ, m * 2⁻¹ = k)
    (h0 : I.lt 0 (m * 2⁻¹)) : ∃ k : ℕ, m = 2 * (k : 𝕜) := by
  obtain ⟨k, hk⟩ := h
  have hp : 0 < k := L.lt_intCast 0 k (by rw [← hk]; simpa using h0)
  refine ⟨k.toNat, ?_⟩
  have h1 : ((k.toNat : ℤ) : 𝕜) = k := by rw [Int.toNat_of_nonneg hp.le]
  rw [Int.cast_natCast] at h1
  rw [h1, ← hk]
  ring

end OSR.Toolkit
