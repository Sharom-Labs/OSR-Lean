module

public import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section

/-!
# `₂F₁` for a binomial, where the exponent may be a natural number

`Hypergeometric2F1DerivativeLaws.binom` needs `a > 0` and an exponent `p` that is not an integer. For a natural number
`p` the function is a polynomial, and the same formula holds for every `a ≠ 0`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The exponent is a natural number and `a ≠ 0`, or it is not an integer and `a > 0`. -/
def IsAdmissibleBinomialExponent (I : FieldInterpretation 𝕜) (a p : 𝕜) : Prop :=
  (a ≠ 0 ∧ ∃ n : ℕ, p = n) ∨ (I.lt 0 a ∧ ∀ k : ℤ, p ≠ k)

namespace Hypergeometric2F1DerivativeLaws

theorem IsAdmissibleBinomialExponent.base_ne_zero (H : Hypergeometric2F1DerivativeLaws I P F Off) {a p : 𝕜} (h : IsAdmissibleBinomialExponent I a p) : a ≠ 0 :=
  h.elim (·.1) fun h => (H.inv_pos a h.1).2

/-- The range from conditions: `p` is an integer or `a > 0`, and `p` is not an integer or `p ≥ 0`. -/
theorem IsAdmissibleBinomialExponent.of_int_or_pos_of_not_int_or_nonneg (H : Hypergeometric2F1DerivativeLaws I P F Off) {a p : 𝕜} (h0 : a ≠ 0)
    (h1 : (∃ k : ℤ, p = k) ∨ I.lt 0 a) (h2 : (∀ k : ℤ, ¬p = k) ∨ I.lt 0 p ∨ p = 0) :
    IsAdmissibleBinomialExponent I a p := by
  by_cases hp : ∃ k : ℤ, p = k
  · obtain ⟨k, hk⟩ := hp
    refine .inl ⟨h0, ?_⟩
    rcases h2 with h | h | h
    · exact absurd hk (h k)
    · obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
      · exact ⟨n, by simpa using hk⟩
      · exact absurd ⟨n, by simpa using hk⟩ (H.pos p h)
    · exact ⟨0, by simpa using h⟩
  · exact .inr ⟨h1.resolve_left hp, fun k h => hp ⟨k, h⟩⟩

theorem not_isNonpositiveInteger_of_ne_intCast_or_pos (H : Hypergeometric2F1DerivativeLaws I P F Off) {B : 𝕜} (h : (∀ k : ℤ, ¬B = k) ∨ I.lt 0 B) :
    ¬IsNonpositiveInteger B :=
  h.elim (fun h => not_isNonpositiveInteger_of_ne_intCast h) (H.pos B)

theorem ne_zero_of_not_isNonpositiveInteger {B : 𝕜} (h : ¬IsNonpositiveInteger B) : B ≠ 0 :=
  fun e => h ⟨0, by simpa using e⟩

/-- The power of `u = e (e⁻¹ u)`, and where `1 - e⁻¹ u` lies. -/
theorem pow_eq_mul_pow_inv_mul_of_admissible (H : Hypergeometric2F1DerivativeLaws I P F Off) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {e p u : 𝕜}
    (h : IsAdmissibleBinomialExponent I e p) (hd : P.powDefined u p) :
    P.powDefined (e⁻¹ * u) p ∧ P.powDefined e p ∧ P.pow u p = P.pow e p * P.pow (e⁻¹ * u) p ∧
      (Off (1 - e⁻¹ * u) ∨ IsNonpositiveInteger (-p)) := by
  have he := IsAdmissibleBinomialExponent.base_ne_zero H h
  rcases h with ⟨-, n, rfl⟩ | ⟨ha, hp⟩
  · have hu := K.ne_zero _ _ hd
    have h1 : ∀ w : 𝕜, P.pow w (n : 𝕜) = w ^ n := fun w => by
      have := K.pow_int w n
      simpa using this
    have h2 : ∀ w : 𝕜, w ≠ 0 → P.powDefined w (n : 𝕜) := fun w hw => by
      simpa using K.int_defined w n hw
    refine ⟨h2 _ (mul_ne_zero (inv_ne_zero he) hu), h2 _ he, ?_, .inr ⟨n, rfl⟩⟩
    rw [h1, h1, h1, ← mul_pow, mul_inv_cancel_left₀ he]
  · obtain ⟨h1, h2, h3⟩ := H.split A ha hd
    exact ⟨h1, h2, h3, .inl (H.off _ _ h1 hp)⟩

/-- The power of `e u`, and where `1 - e u` lies. -/
theorem pow_mul_eq_mul_pow_of_admissible (H : Hypergeometric2F1DerivativeLaws I P F Off) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {e p u : 𝕜}
    (h : IsAdmissibleBinomialExponent I e p) (hd : P.powDefined u p) :
    P.powDefined e p ∧ P.pow (e * u) p = P.pow e p * P.pow u p ∧
      (Off (1 - e * u) ∨ IsNonpositiveInteger (-p)) := by
  have he := IsAdmissibleBinomialExponent.base_ne_zero H h
  rcases h with ⟨-, n, rfl⟩ | ⟨ha, hp⟩
  · have h1 : ∀ w : 𝕜, P.pow w (n : 𝕜) = w ^ n := fun w => by
      have := K.pow_int w n
      simpa using this
    exact ⟨by simpa using K.int_defined e n he, by rw [h1, h1, h1, mul_pow], .inr ⟨n, rfl⟩⟩
  · have h1 := H.scale _ _ _ ha hd
    obtain ⟨h2, h3⟩ := A.mul_base e u p (.inr ha) h1 hd
    exact ⟨h2, h3, .inl (H.off _ _ h1 hp)⟩

/-- `binomial_domain_and_pow_eq` for an exponent in the range. -/
theorem binomial_domain_and_pow_eq_of_admissible (H : Hypergeometric2F1DerivativeLaws I P F Off) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    {a b B c p w : 𝕜} (h : IsAdmissibleBinomialExponent I a p) (hB : ¬IsNonpositiveInteger B) (hc : c = B + 1)
    (hd : P.powDefined (a + b * w) p) :
    Hypergeometric2F1Domain Off (-p) B c (-(b * w * a⁻¹)) ∧
      P.pow (a + b * w) p = P.pow a p * P.pow (1 - -(b * w * a⁻¹)) p := by
  have ha0 := IsAdmissibleBinomialExponent.base_ne_zero H h
  obtain ⟨-, -, h2, h3⟩ := H.pow_eq_mul_pow_inv_mul_of_admissible K A h hd
  have e : 1 - -(b * w * a⁻¹) = a⁻¹ * (a + b * w) := by field_simp; ring
  rw [← e, sub_sub_cancel] at h3
  exact ⟨.inl ⟨hc, hB, h3⟩, by rw [e, h2]⟩

/-- `hasDerivAt_binomial_power_antiderivative` for an exponent in the range. -/
theorem hasDerivAt_binomial_power_antiderivative_of_admissible (H : Hypergeometric2F1DerivativeLaws I P F Off) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    {a b B c p ρ t : 𝕜} {w y : 𝕜 → 𝕜} (h : IsAdmissibleBinomialExponent I a p) (hB : ¬IsNonpositiveInteger B)
    (hc : c = B + 1) (hd : P.powDefined (a + b * w t) p) (hw : HasDerivAt w (ρ * w t) t)
    (hy : HasDerivAt y (B * ρ * y t) t) :
    HasDerivAt (fun v => P.pow a p * (y v * F (-p) B c (-(b * w v * a⁻¹))))
      (B * ρ * y t * P.pow (a + b * w t) p) t := by
  have ha0 := IsAdmissibleBinomialExponent.base_ne_zero H h
  obtain ⟨-, h2⟩ := H.binomial_domain_and_pow_eq_of_admissible K A (c := c) h hB hc hd
  obtain ⟨-, -, -, h3⟩ := H.pow_eq_mul_pow_inv_mul_of_admissible K A h hd
  have e : 1 - -(b * w t * a⁻¹) = a⁻¹ * (a + b * w t) := by field_simp; ring
  rw [← e, sub_sub_cancel] at h3
  subst hc
  obtain ⟨F', h4, h5⟩ := H.deriv (-p) B _ hB h3
  have hz := ((hw.const_mul b).mul_const a⁻¹).fun_neg
  refine ((hy.fun_mul (h4.comp t hz)).const_mul (P.pow a p)).congr_deriv ?_
  rw [h2]
  rw [neg_neg] at h5
  simp only [Function.comp]
  linear_combination P.pow a p * ρ * y t * h5

end Hypergeometric2F1DerivativeLaws

end OSR.Toolkit
