module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Reduction formulas with the quotient and the remainder of a polynomial

Rules for `P(x) (a + b x)^m …` divide the polynomial `P` by a base: `P = Q D + R`, where `Q` and `R`
are `PolynomialQuotient[P, D, x]` and `PolynomialRemainder[P, D, x]`.

* `division`: both have a value at every point, and the identity holds there;
* `division_linear`: for `D = a + b x` the remainder is constant;
* `division_quadratic`: for `D = a + b x + c x²` it is `r₀ + r₁ x`, and `Coeff` reads `r₀` and `r₁`;
* `coeff_linear`: `Coeff` of a function that is `r₀ + r₁ x`.
-/

namespace OSR.Toolkit

open OSR OSR.Heads Polynomial

variable {α : Type} [Field α] [CharZero α] {E : Ext α} {f g : PFun α}

omit [CharZero α] in
/-- A numeral read as an integer. -/
theorem toInt_ofNat (I : Interp α) (n : ℕ) [n.AtLeastTwo] :
    I.toInt? (ofNat(n) : α) = some (ofNat(n) : ℤ) := by
  simpa using I.toInt?_cast (ofNat(n) : ℤ)

omit [CharZero α] in
theorem toInt_one (I : Interp α) : I.toInt? (1 : α) = some 1 := by simpa using I.toInt?_cast 1

omit [CharZero α] in
theorem toInt_neg_one (I : Interp α) : I.toInt? (-1 : α) = some (-1) := by
  simpa using I.toInt?_cast (-1)

omit [CharZero α] in
/-- A natural number read as an integer. -/
theorem toInt_natCast (I : Interp α) (n : ℕ) : I.toInt? (n : α) = some (n : ℤ) := by
  simpa using I.toInt?_cast n

/-- `P = Q D + R` at every point. -/
theorem division (hQ : E.Gives polynomialQuotient.sym quotientMeaning)
    (hR : E.Gives polynomialRemainder.sym remainderMeaning) (hf : IsPoly f) (hg : IsPoly g)
    (h0 : ∃ v, g.val v ≠ 0) (t : α) :
    E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
      E.bindDefined polynomialRemainder.sym [f, g] [t] ∧
        f.val t = E.bind polynomialQuotient.sym [f.val, g.val] [t] * g.val t +
          E.bind polynomialRemainder.sym [f.val, g.val] [t] := by
  obtain ⟨v, hv⟩ := h0
  have h : toPoly g.val ≠ 0 := fun h => hv (by rw [← toPoly_eval hg, h, eval_zero])
  refine ⟨(hQ.2 _ _).2 ⟨hf, hg, h⟩, (hR.2 _ _).2 ⟨hf, hg, h⟩, ?_⟩
  rw [hQ.1, hR.1]
  change _ = (toPoly f.val / toPoly g.val).eval t * _ + (toPoly f.val % toPoly g.val).eval t
  rw [← toPoly_eval hf, ← toPoly_eval hg, ← eval_mul, ← eval_add, mul_comm,
    EuclideanDomain.div_add_mod]

/-- The degree and the leading coefficient of a polynomial that is not `0`. -/
theorem degree_and_leading (hC : E.Gives coefficient.sym coeffMeaning)
    (hX : E.Gives exponent.sym exponMeaning) (hf : IsPoly f)
    (h0 : E.bindDefined exponent.sym [f] []) :
    ∃ (n : ℕ) (k : α), (E.bindDefined exponent.sym [f] [] ∧
        E.bind exponent.sym [f.val] [] = n) ∧
      E.bindDefined coefficient.sym [f] [(n : α)] ∧
        E.bind coefficient.sym [f.val] [(n : α)] = k :=
  ⟨_, _, ⟨h0, expon_eq hX f⟩, (coeff_eq hC hf _ rfl).1, rfl⟩

omit [CharZero α] in
/-- An integer power whose exponent is a multiple of `n` and an integer. -/
theorem zpow_split {u : α} (hu : u ≠ 0) (i n k : ℤ) : u ^ (i * n + k) = (u ^ n) ^ i * u ^ k := by
  rw [zpow_add₀ hu, mul_comm i, zpow_mul]

/-- The coefficients of a polynomial function `r₀ + r₁ x`. -/
theorem coeff_linear (hC : E.Gives coefficient.sym coeffMeaning) {r0 r1 : α}
    (hf : ∀ v, f.dom v ∧ f.val v = r0 + r1 * v) :
    (E.bindDefined coefficient.sym [f] [0] ∧ E.bind coefficient.sym [f.val] [0] = r0) ∧
      (E.bindDefined coefficient.sym [f] [1] ∧ E.bind coefficient.sym [f.val] [1] = r1) := by
  have h : ∀ v, f.val v = (C r0 + C r1 * X : α[X]).eval v := fun v => by simp [(hf v).2]
  have h1 : IsPoly f := ⟨_, fun v => ⟨(hf v).1, h v⟩⟩
  have h2 := coeff_eq hC h1 0 Nat.cast_zero.symm
  have h3 := coeff_eq hC h1 1 Nat.cast_one.symm
  rw [toPoly_eq h] at h2 h3
  exact ⟨by simpa using h2, by simpa using h3⟩

omit [CharZero α] in
/-- The degree of a remainder. -/
theorem natDegree_mod_lt {p d : α[X]} (h0 : d ≠ 0) {n : ℕ} (hn : 0 < n) (hd : d.natDegree ≤ n) :
    (p % d).natDegree < n := by
  by_cases h : p % d = 0
  · rwa [h, natDegree_zero]
  · exact (natDegree_lt_natDegree h (EuclideanDomain.mod_lt p h0)).trans_le hd

/-- **Division by `a + b x`**: the remainder does not depend on `x`. -/
theorem division_linear (hQ : E.Gives polynomialQuotient.sym quotientMeaning)
    (hR : E.Gives polynomialRemainder.sym remainderMeaning) (hf : IsPoly f) (a b : α)
    (hg : ∀ v, g.dom v ∧ g.val v = a + b * v) (h0 : ∃ v, g.val v ≠ 0) :
    ∃ (q : α → α) (r : α),
      (∀ t, E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
        E.bind polynomialQuotient.sym [f.val, g.val] [t] = q t) ∧
      (∀ t, E.bindDefined polynomialRemainder.sym [f, g] [t] ∧
        E.bind polynomialRemainder.sym [f.val, g.val] [t] = r) ∧
      ∀ t, f.val t = q t * g.val t + r := by
  have e : ∀ v, g.val v = (C a + C b * X : α[X]).eval v := fun v => by simp [(hg v).2]
  have hg' : IsPoly g := ⟨_, fun v => ⟨(hg v).1, e v⟩⟩
  have h1 : (C a + C b * X : α[X]) ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := h0
    exact hv (by rw [e, h, eval_zero])
  have hd := division hQ hR hf hg' h0
  have hr : ∀ t, E.bind polynomialRemainder.sym [f.val, g.val] [t] =
      (toPoly f.val % (C a + C b * X)).coeff 0 := by
    intro t
    rw [hR.1]
    change (toPoly f.val % toPoly g.val).eval t = _
    rw [toPoly_eq e, eval_eq_sum_range' (natDegree_mod_lt h1 one_pos (by compute_degree))]
    simp
  refine ⟨fun t => E.bind polynomialQuotient.sym [f.val, g.val] [t], _,
    fun t => ⟨(hd t).1, rfl⟩, fun t => ⟨(hd t).2.1, hr t⟩, fun t => ?_⟩
  rw [(hd t).2.2, hr t]

/-- **Division by `a + b x + c x²`**: the remainder is `r₀ + r₁ x`, and `Coeff` reads `r₀` and
`r₁`. -/
theorem division_quadratic (hQ : E.Gives polynomialQuotient.sym quotientMeaning)
    (hR : E.Gives polynomialRemainder.sym remainderMeaning) (hf : IsPoly f) (a b c : α)
    (hg : ∀ v, g.dom v ∧ g.val v = a + b * v + c * v ^ 2)
    (h0 : ∃ v, g.val v ≠ 0) :
    ∃ (q : α → α) (r0 r1 : α),
      (∀ t, E.bindDefined polynomialQuotient.sym [f, g] [t] ∧
        E.bind polynomialQuotient.sym [f.val, g.val] [t] = q t) ∧
      (∀ t, E.bindDefined polynomialRemainder.sym [f, g] [t] ∧
        E.bind polynomialRemainder.sym [f.val, g.val] [t] = r0 + r1 * t) ∧
      ∀ t, f.val t = q t * g.val t + (r0 + r1 * t) := by
  have e : ∀ v, g.val v = (C a + C b * X + C c * X ^ 2 : α[X]).eval v :=
    fun v => by simp [(hg v).2]
  have hg' : IsPoly g := ⟨_, fun v => ⟨(hg v).1, e v⟩⟩
  have h1 : (C a + C b * X + C c * X ^ 2 : α[X]) ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := h0
    exact hv (by rw [e, h, eval_zero])
  have hd := division hQ hR hf hg' h0
  have hr : ∀ t, E.bind polynomialRemainder.sym [f.val, g.val] [t] =
      (toPoly f.val % (C a + C b * X + C c * X ^ 2)).coeff 0 +
        (toPoly f.val % (C a + C b * X + C c * X ^ 2)).coeff 1 * t := by
    intro t
    rw [hR.1]
    change (toPoly f.val % toPoly g.val).eval t = _
    rw [toPoly_eq e, eval_eq_sum_range' (natDegree_mod_lt (n := 2) h1 (by decide) (by compute_degree))]
    simp [Finset.sum_range_succ]
  refine ⟨fun t => E.bind polynomialQuotient.sym [f.val, g.val] [t], _, _,
    fun t => ⟨(hd t).1, rfl⟩, fun t => ⟨(hd t).2.1, hr t⟩, fun t => ?_⟩
  rw [(hd t).2.2, hr t]

end OSR.Toolkit
