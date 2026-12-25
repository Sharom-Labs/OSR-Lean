module

public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

/-!
# The constant term and one coefficient of a polynomial, and the quotient by `x²`
-/

namespace OSR.Toolkit

open OSR OSR.Heads Polynomial

variable {α : Type} [Field α] [CharZero α] {E : HeadInterpretation α} {f g : PartialFunction α}

/-- A coefficient of a polynomial has a value. -/
theorem exists_coeff (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) (hf : IsPolynomialFunction f) {k : α} (n : ℕ)
    (hk : k = n) : ∃ K, E.bindDefined polynomialCoefficient.sym [f] [k] ∧
      E.bind polynomialCoefficient.sym [f.val] [k] = K :=
  ⟨_, coefficient_head_eq_polynomial_coeff hC hf n hk⟩

/-- The constant term of a polynomial is its value at `0`. -/
theorem coeff_zero (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) (hf : IsPolynomialFunction f) :
    E.bindDefined polynomialCoefficient.sym [f] [0] ∧
      E.bind polynomialCoefficient.sym [f.val] [0] = f.val 0 := by
  have h := coefficient_head_eq_polynomial_coeff hC hf 0 Nat.cast_zero.symm
  rwa [coeff_zero_eq_eval_zero, polynomialOfFunction_eval hf] at h

omit [CharZero α] in
/-- `P(x²)` is a polynomial. -/
theorem isPolynomialFunction_comp_sq (hf : IsPolynomialFunction f) : IsPolynomialFunction (⟨fun v => f.val (v ^ 2), fun _ => True⟩ : PartialFunction α) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨expand α 2 p, fun v => ⟨trivial, by rw [expand_eval]; exact (hp _).2⟩⟩

/-- **The quotient by `x²`** of a polynomial in `x²` without a constant term. -/
theorem exists_polynomialQuotient_by_sq (hQ : E.GivesMeaning polynomialQuotient.sym polynomialQuotientMeaning) {p : α[X]}
    (hf : ∀ v, f.dom v ∧ f.val v = p.eval (v ^ 2)) (h0 : f.val 0 = 0)
    (hg : ∀ v, g.dom v ∧ g.val v = v ^ 2) :
    ∃ q : α → α, (∀ t, E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
        E.bind polynomialQuotient.sym [f.val, g.val] [t] = q t) ∧
      ∀ t, f.val t = q t * t ^ 2 := by
  have e : ∀ v, g.val v = (X ^ 2 : α[X]).eval v := fun v => by rw [(hg v).2, eval_pow, eval_X]
  have hp : p.eval 0 = 0 := by simpa [h0] using ((hf 0).2).symm
  obtain ⟨r, rfl⟩ : X ∣ p := X_dvd_iff.2 (by rwa [coeff_zero_eq_eval_zero])
  have e' : ∀ v, f.val v = (expand α 2 r * X ^ 2).eval v := fun v => by
    rw [(hf v).2, eval_mul, eval_mul, expand_eval, eval_pow, eval_X, eval_X, mul_comm]
  have hX : (X ^ 2 : α[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
  refine ⟨fun t => (expand α 2 r).eval t, fun t => ⟨(hQ.2 _ _).2
    ⟨⟨_, fun v => ⟨(hf v).1, e' v⟩⟩, ⟨_, fun v => ⟨(hg v).1, e v⟩⟩, by rwa [polynomialOfFunction_eq e]⟩, ?_⟩, fun t => ?_⟩
  · rw [hQ.1]
    change (polynomialOfFunction f.val / polynomialOfFunction g.val).eval t = _
    rw [polynomialOfFunction_eq e, polynomialOfFunction_eq e', mul_div_cancel_right₀ _ hX]
  · rw [e', eval_mul, eval_pow, eval_X]

/-- A positive integer is a natural number plus 1. -/
theorem natural_succ {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : FractionalPower.PowerExtension I} (L : PolynomialLawsNearPoint I P) {p : 𝕜} (h : ∃ k : ℤ, p = k) (h0 : I.lt 0 p) :
    ∃ k : ℕ, p = k + 1 := by
  obtain ⟨k, rfl⟩ := h
  have hp : 0 < k := L.lt_intCast 0 k (by simpa using h0)
  refine ⟨(k - 1).toNat, ?_⟩
  have h1 : (((k - 1).toNat : ℤ) : 𝕜) = ((k - 1 : ℤ) : 𝕜) := by rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at h1
  rw [h1]
  push_cast
  ring

end OSR.Toolkit
