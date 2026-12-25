module

public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-!
# Linear combinations of integrals: polynomial heads

Rules on a polynomial `P(x)` write it as a quotient times a divisor (`PolynomialQuotient`), by its
coefficients (`Coeff`, `Expon`).  In each case the new integrand is the old one because of one
identity between values:

* `poly_quotient_mul`, `polynomialQuotient_mul_self_of_constant_coefficient_zero`: `Q(t) D(t) = P(t)` if the remainder is `0`;
* `polynomialQuotient_of_product`: the quotient of a product by one of its factors;
* `eval_two`, `eval_eq_coefficients_of_natDegree_lt_four`: `P(t) = c₀ + c₁ t + c₂ t² (+ c₃ t³)` if the degree is at most 2 (3).

`PolynomialLawsNearPoint` adds to `InterpretationLawsNearPoint` what the conditions on degrees need: the order of the integers.
-/

namespace OSR.Toolkit

open OSR OSR.Heads Polynomial

/-- What a condition with a predicate head says. -/
theorem conditionHoldsWithPowers_pred {α : Type} [Field α] (I : FieldInterpretation α) (P : FractionalPower.PowerExtension I)
    (env : String → α) (s : OpenMathSymbol) (x : String) (b a : Expr) :
    FractionalPower.ConditionHoldsWithPowers I P env (.pred s x b a) = (FractionalPower.DefinedArgumentsWithPowers I P env a ∧
      FractionalPower.DefinedSomewhereWithPowers I P env x b ∧ I.ext.pred s (FractionalPower.evalBodiesAsFunctionsWithPowers I P env x b)
        (FractionalPower.evalArgumentsWithPowers I P env a)) := rfl

/-- An integer power with exponent `n ≥ 0` is defined at every point. -/
theorem natural_power_definedness_condition {α : Type} [Field α] (n : ℕ) (v : α) :
    ∃ k : ℤ, some (n : ℤ) = some k ∧ (k < 0 → ¬ v = 0) :=
  ⟨n, rfl, fun h => absurd h (by omega)⟩

/-- The laws for rules on polynomials: a comparison of integers is the usual one. -/
structure PolynomialLawsNearPoint {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    (P : FractionalPower.PowerExtension I) : Prop extends InterpretationLawsNearPoint I P where
  lt_intCast : ∀ m n : ℤ, I.lt (m : 𝕜) (n : 𝕜) → m < n
  /-- Where a power with an exponent that is not an integer is defined, every power is. -/
  pow_of_nonint : ∀ u p q : 𝕜, (¬∃ k : ℤ, p = k) → P.powDefined u p → P.powDefined u q

theorem PolynomialLawsNearPoint.realWithHeads (E : HeadInterpretation ℝ) :
    PolynomialLawsNearPoint (FieldInterpretation.real.withHeadInterpretation E) (FractionalPower.PowerExtension.realWithHeads E) :=
  ⟨InterpretationLawsNearPoint.realWithHeads E, fun _ _ h => Int.cast_lt.1 (show ((_ : ℤ) : ℝ) < _ from h),
    fun _ _ _ hp h => h.elim .inl fun ⟨_, k, hk⟩ => (hp ⟨k, hk⟩).elim⟩

theorem PolynomialLawsNearPoint.complexWithHeads (E : HeadInterpretation ℂ) :
    PolynomialLawsNearPoint (FieldInterpretation.complex.withHeadInterpretation E) (FractionalPower.PowerExtension.complexWithHeads E) :=
  ⟨InterpretationLawsNearPoint.complexWithHeads E, fun m n h => by
    have h1 : (m : ℂ).re < (n : ℂ).re := h.2.2
    rwa [Complex.intCast_re, Complex.intCast_re, Int.cast_lt] at h1,
    fun _ _ _ hp h => h.elim .inl fun ⟨_, k, hk⟩ => (hp ⟨k, hk⟩).elim⟩

theorem PolynomialLawsNearPoint.real : PolynomialLawsNearPoint FieldInterpretation.real FractionalPower.PowerExtension.real :=
  ⟨InterpretationLawsNearPoint.real, (realWithHeads FieldInterpretation.real.ext).lt_intCast,
    (realWithHeads FieldInterpretation.real.ext).pow_of_nonint⟩

theorem PolynomialLawsNearPoint.complex : PolynomialLawsNearPoint FieldInterpretation.complex FractionalPower.PowerExtension.complex :=
  ⟨InterpretationLawsNearPoint.complex, (complexWithHeads FieldInterpretation.complex.ext).lt_intCast,
    (complexWithHeads FieldInterpretation.complex.ext).pow_of_nonint⟩

theorem PolynomialLawsNearPoint.lt_natCast {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : FractionalPower.PowerExtension I} (L : PolynomialLawsNearPoint I P) (m n : ℕ)
    (h : I.lt (m : 𝕜) (n : 𝕜)) : m < n := by
  have h1 := L.lt_intCast m n (by rwa [Int.cast_natCast, Int.cast_natCast])
  exact_mod_cast h1

/-- An integer that a condition makes positive is a natural number. -/
theorem PolynomialLawsNearPoint.exists_pos_nat_eq_of_int_pos {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : FractionalPower.PowerExtension I} (L : PolynomialLawsNearPoint I P) {e : 𝕜} (k : ℤ) (he : e = k)
    (h : I.lt 0 e) : ∃ K : ℕ, 0 < K ∧ e = K := by
  have h1 := L.lt_intCast 0 k (by rwa [Int.cast_zero, ← he])
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le h1.le
  exact ⟨K, by exact_mod_cast h1, by rw [he, Int.cast_natCast]⟩

variable {α : Type} [Field α] [CharZero α] {E : HeadInterpretation α}

theorem polynomialOfFunction_eval {f : PartialFunction α} (h : IsPolynomialFunction f) (t : α) : (polynomialOfFunction f.val).eval t = f.val t := by
  obtain ⟨p, hp⟩ := h
  rw [polynomialOfFunction_eq fun v => (hp v).2, (hp t).2]

/-- A quotient without remainder, as a polynomial function. -/
theorem polynomialOfFunction_div_eval_mul_of_mod_eq_zero {f g : PartialFunction α} (hf : IsPolynomialFunction f) (hg : IsPolynomialFunction g)
    (hr : polynomialOfFunction f.val % polynomialOfFunction g.val = 0) (t : α) :
    (polynomialOfFunction f.val / polynomialOfFunction g.val).eval t * g.val t = f.val t := by
  rw [← polynomialOfFunction_eval hf, ← polynomialOfFunction_eval hg, ← eval_mul, mul_comm]
  congr 1
  simpa [hr] using EuclideanDomain.div_add_mod (polynomialOfFunction f.val) (polynomialOfFunction g.val)

/-- **`PolynomialQuotient` with remainder `0`**: the quotient is defined, and times the divisor it
is the polynomial. -/
theorem poly_quotient_mul (hP : E.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hQ : E.GivesMeaning polynomialQuotient.sym polynomialQuotientMeaning)
    (hR : E.GivesMeaning polynomialRemainder.sym polynomialRemainderMeaning)
    (hI : E.GivesMeaning identicallyEqual.sym identicallyEqualMeaning) {f g : PartialFunction α} {r z : PartialFunction α}
    (h1 : E.pred isPolynomial.sym [f] []) (h2 : E.pred identicallyEqual.sym [r, z] [])
    (hr : ∀ v, r.val v = E.bind polynomialRemainder.sym [f.val, g.val] [v])
    (hz : ∀ v, z.val v = 0) (hg : IsPolynomialFunction g) (hg0 : ∃ v, g.val v ≠ 0) (t : α) :
    E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
      E.bind polynomialQuotient.sym [f.val, g.val] [t] * g.val t = f.val t := by
  have hf : IsPolynomialFunction f := (hP _ _).1 h1
  have h3 := (hI _ _).1 h2
  obtain ⟨v, hv⟩ := hg0
  refine ⟨(hQ.2 _ _).2 ⟨hf, hg, fun h => hv (by rw [← polynomialOfFunction_eval hg, h, eval_zero])⟩, ?_⟩
  rw [hQ.1]
  refine polynomialOfFunction_div_eval_mul_of_mod_eq_zero hf hg (Polynomial.funext fun v => ?_) t
  have h4 := (h3 v).2.2
  rw [hr, hz, hR.1] at h4
  simpa using h4

/-- **`PolynomialQuotient[P, x]`** for a polynomial with constant coefficient `0`. -/
theorem polynomialQuotient_mul_self_of_constant_coefficient_zero (hP : E.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hQ : E.GivesMeaning polynomialQuotient.sym polynomialQuotientMeaning)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) {f g : PartialFunction α}
    (h1 : E.pred isPolynomial.sym [f] []) (h2 : E.bind polynomialCoefficient.sym [f.val] [0] = 0)
    (hg : ∀ v, g.dom v ∧ g.val v = v) (t : α) :
    E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
      E.bind polynomialQuotient.sym [f.val, g.val] [t] * t = f.val t := by
  have hf : IsPolynomialFunction f := (hP _ _).1 h1
  have hg' : IsPolynomialFunction g := ⟨X, fun v => ⟨(hg v).1, by rw [(hg v).2, eval_X]⟩⟩
  have hX : polynomialOfFunction g.val = X := polynomialOfFunction_eq fun v => by rw [(hg v).2, eval_X]
  refine ⟨(hQ.2 _ _).2 ⟨hf, hg', hX ▸ X_ne_zero⟩, ?_⟩
  rw [hQ.1]
  have h3 : (polynomialOfFunction f.val).coeff 0 = 0 := by
    rw [hC.1] at h2
    have h4 : natValue? (0 : α) = some 0 := by
      have h5 : ∃ n : ℕ, (n : α) = 0 := ⟨0, Nat.cast_zero⟩
      rw [natValue?, dite_eq_left h5]
      exact congrArg some (Nat.cast_eq_zero.1 h5.choose_spec)
    simpa only [h4] using h2
  have h5 := polynomialOfFunction_div_eval_mul_of_mod_eq_zero hf hg' (by
    rw [hX]; exact (EuclideanDomain.mod_eq_zero).2 (X_dvd_iff.2 h3)) t
  rwa [(hg t).2] at h5

theorem natValue_cast (n : ℕ) : natValue? (n : α) = some n := by
  have h : ∃ k : ℕ, (k : α) = n := ⟨n, rfl⟩
  rw [natValue?, dite_eq_left h]
  exact congrArg some (Nat.cast_injective h.choose_spec)

/-- `Coeff[P, x, k]`. -/
theorem coefficient_head_eq_polynomial_coeff (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) {f : PartialFunction α} (hf : IsPolynomialFunction f)
    {k : α} (n : ℕ) (hk : k = n) :
    E.bindDefined polynomialCoefficient.sym [f] [k] ∧
      E.bind polynomialCoefficient.sym [f.val] [k] = (polynomialOfFunction f.val).coeff n := by
  subst hk
  exact ⟨(hC.2 _ _).2 ⟨hf, n, rfl⟩, by rw [hC.1]; simp only [natValue_cast]⟩

omit [CharZero α] in
/-- `Expon[P, x]`. -/
theorem exponent_head_eq_natDegree (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (f : PartialFunction α) :
    E.bind polynomialDegree.sym [f.val] [] = ((polynomialOfFunction f.val).natDegree : α) := hX.1 _ _

/-- A degree that a condition fixes. -/
theorem natDegree_eq_of_exponent_head_eq (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) {f : PartialFunction α} (n : ℕ)
    (h : E.bind polynomialDegree.sym [f.val] [] = n) : (polynomialOfFunction f.val).natDegree = n := by
  rw [exponent_head_eq_natDegree hX] at h
  exact Nat.cast_injective h

/-- A degree that a condition bounds. -/
theorem natDegree_lt_succ_of_exponent_head_le {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : FractionalPower.PowerExtension I} (L : PolynomialLawsNearPoint I P)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) {f : PartialFunction 𝕜} (n : ℕ)
    (h : I.lt (I.ext.bind polynomialDegree.sym [f.val] []) n ∨ (n : 𝕜) = I.ext.bind polynomialDegree.sym [f.val]
        []) :
    (polynomialOfFunction f.val).natDegree < n + 1 := by
  rw [exponent_head_eq_natDegree hX] at h
  rcases h with h | h
  · exact Nat.lt_succ_of_lt (L.lt_natCast _ _ h)
  · exact Nat.lt_succ_of_le (Nat.cast_injective h).ge

/-- The value of a polynomial by its coefficients. -/
theorem eval_coefficients {f : PartialFunction α} (hf : IsPolynomialFunction f) {n : ℕ} (hn : (polynomialOfFunction f.val).natDegree < n) (t :
    α) :
    f.val t = ∑ i ∈ Finset.range n, (polynomialOfFunction f.val).coeff i * t ^ i := by
  rw [← polynomialOfFunction_eval hf, eval_eq_sum_range' hn]

/-- A polynomial with degree at most 2. -/
theorem eval_eq_coefficients_of_natDegree_lt_three (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) {f : PartialFunction α} (hf : IsPolynomialFunction f)
    (hn : (polynomialOfFunction f.val).natDegree < 3) (t : α) :
    f.val t = E.bind polynomialCoefficient.sym [f.val] [0] + E.bind polynomialCoefficient.sym [f.val] [1] * t +
      E.bind polynomialCoefficient.sym [f.val] [2] * t ^ 2 := by
  rw [(coefficient_head_eq_polynomial_coeff hC hf 0 Nat.cast_zero.symm).2, (coefficient_head_eq_polynomial_coeff hC hf 1 Nat.cast_one.symm).2,
    (coefficient_head_eq_polynomial_coeff hC hf 2 (Nat.cast_ofNat (n := 2)).symm).2, eval_coefficients hf hn]
  simp [Finset.sum_range_succ]

/-- A polynomial with degree at most 3. -/
theorem eval_eq_coefficients_of_natDegree_lt_four (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) {f : PartialFunction α} (hf : IsPolynomialFunction f)
    (hn : (polynomialOfFunction f.val).natDegree < 4) (t : α) :
    f.val t = E.bind polynomialCoefficient.sym [f.val] [0] + E.bind polynomialCoefficient.sym [f.val] [1] * t +
      E.bind polynomialCoefficient.sym [f.val] [2] * t ^ 2 + E.bind polynomialCoefficient.sym [f.val] [3] * t ^ 3 := by
  rw [(coefficient_head_eq_polynomial_coeff hC hf 0 Nat.cast_zero.symm).2, (coefficient_head_eq_polynomial_coeff hC hf 1 Nat.cast_one.symm).2,
    (coefficient_head_eq_polynomial_coeff hC hf 2 (Nat.cast_ofNat (n := 2)).symm).2,
    (coefficient_head_eq_polynomial_coeff hC hf 3 (Nat.cast_ofNat (n := 3)).symm).2, eval_coefficients hf hn]
  simp [Finset.sum_range_succ]

/-- A coefficient with a numeral as index is defined. -/
theorem coeff_defined (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) {f : PartialFunction α} (hf : IsPolynomialFunction f) :
    E.bindDefined polynomialCoefficient.sym [f] [0] ∧ E.bindDefined polynomialCoefficient.sym [f] [1] ∧
      E.bindDefined polynomialCoefficient.sym [f] [2] ∧ E.bindDefined polynomialCoefficient.sym [f] [3] :=
  ⟨(coefficient_head_eq_polynomial_coeff hC hf 0 Nat.cast_zero.symm).1, (coefficient_head_eq_polynomial_coeff hC hf 1 Nat.cast_one.symm).1,
    (coefficient_head_eq_polynomial_coeff hC hf 2 (Nat.cast_ofNat (n := 2)).symm).1,
    (coefficient_head_eq_polynomial_coeff hC hf 3 (Nat.cast_ofNat (n := 3)).symm).1⟩

/-- **A quotient by a factor of a product.** -/
theorem polynomialQuotient_of_product (hQ : E.GivesMeaning polynomialQuotient.sym polynomialQuotientMeaning) {f g a : PartialFunction α}
    (hg : IsPolynomialFunction g) (ha : IsPolynomialFunction a) (hf : ∀ v, f.dom v ∧ f.val v = g.val v * a.val v)
    (hg0 : ∃ v, g.val v ≠ 0) (t : α) :
    E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
      E.bind polynomialQuotient.sym [f.val, g.val] [t] = a.val t := by
  obtain ⟨v, hv⟩ := hg0
  have h0 : polynomialOfFunction g.val ≠ 0 := fun h => hv (by rw [← polynomialOfFunction_eval hg, h, eval_zero])
  have h1 : ∀ v, f.val v = (polynomialOfFunction g.val * polynomialOfFunction a.val).eval v := fun v => by
    rw [(hf v).2, eval_mul, polynomialOfFunction_eval hg, polynomialOfFunction_eval ha]
  refine ⟨(hQ.2 _ _).2 ⟨⟨_, fun v => ⟨(hf v).1, h1 v⟩⟩, hg, h0⟩, ?_⟩
  rw [hQ.1]
  change (polynomialOfFunction f.val / polynomialOfFunction g.val).eval t = _
  rw [polynomialOfFunction_eq h1, mul_div_cancel_left₀ _ h0, polynomialOfFunction_eval ha]

end OSR.Toolkit
