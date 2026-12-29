module

public import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section
noncomputable section

/-! # Exponentials times `₂F₁` for a negative integer exponent

`∫ F^(c (a + b x)) f(w)^j dx` for `w' = ε`, `j < 0`, where `f(w)` is `sec`, `csc`, or `csch`, a
multiple of `e^w/(1 - σ e^(2 w))`.  `₂F₁(j, …)` is then a polynomial, so its cut plays no part. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem isNonpositiveInteger_of_neg {j : ℤ} (h : j < 0) : IsNonpositiveInteger (j : 𝕜) :=
  ⟨(-j).toNat, by
    rw [show (((-j).toNat : ℕ) : 𝕜) = (((-j).toNat : ℤ) : 𝕜) by push_cast; rfl,
      Int.toNat_of_nonneg (by omega)]
    push_cast; ring⟩

theorem isNonpositiveInteger_of_nonpos {j : ℤ} (h : j ≤ 0) : IsNonpositiveInteger (j : 𝕜) := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact isNonpositiveInteger_of_neg h
  · exact ⟨0, by simp⟩

/-- In the written family `₂F₁(a, β; β + 1; z)`, the alternate symmetric
branch does not fill a pole or extend the argument domain. -/
theorem hypergeometric2F1Domain_add_one_iff {a β z : 𝕜} :
    Hypergeometric2F1Domain Off a β (β + 1) z ↔
      ¬IsNonpositiveInteger β ∧ (Off z ∨ IsNonpositiveInteger a) := by
  constructor
  · rintro (⟨_, hb, hz⟩ | ⟨he, hb, hz⟩)
    · exact ⟨hb, hz⟩
    · have hEq : β = a := add_right_cancel he
      simpa only [hEq] using And.intro hb hz
  · exact fun ⟨hb, hz⟩ => .inl ⟨rfl, hb, hz⟩

/-- The derivative of `e^(j w) F^(c (a + b x)) ₂F₁(j, κ; κ + 1; σ e^(2 w))`, on its hypergeometric domain. -/
theorem Hypergeometric2F1DerivativeLaws.hasDerivAt_exp_mul_pow_mul_hypergeometric_on_domain (H : Hypergeometric2F1DerivativeLaws I P F Off) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I)
    {j : ℤ} {κ γ σ ε Fb a b c t : 𝕜} {w : 𝕜 → 𝕜} (hκ : ¬IsNonpositiveInteger κ)
    (hcut : Off (σ * I.exp (2 * w t)) ∨ IsNonpositiveInteger (j : 𝕜))
    (hγ : γ = κ + 1) (hw : HasDerivAt w ε t) (lF : I.lnDefined Fb)
    (e : ε * j + b * c * I.ln Fb = κ * (2 * ε)) :
    HasDerivAt (fun v => I.exp (j * w v) * P.pow Fb (c * (a + b * v)) *
        F j κ γ (σ * I.exp (2 * w v)))
      (κ * (2 * ε) * (I.exp (j * w t) * P.pow Fb (c * (a + b * t))) *
        P.pow (1 - σ * I.exp (2 * w t)) (-j)) t := by
  subst hγ
  have d1 := (C.exp (j * w t)).comp t (hw.const_mul (j : 𝕜))
  have d2 := ((C.exp (2 * w t)).comp t (hw.const_mul (2 : 𝕜))).const_mul σ
  have d3 := (A.const_base Fb (c * (a + b * t)) lF).comp t
    ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)
  obtain ⟨F', h1, h2⟩ := H.deriv (j : 𝕜) κ (σ * I.exp (2 * w t)) hκ hcut
  refine ((d1.fun_mul d3).fun_mul (h1.comp t d2)).congr_deriv ?_
  simp only [Function.comp]
  linear_combination 2 * ε * (I.exp (j * w t) * P.pow Fb (c * (a + b * t))) * h2 +
    I.exp (j * w t) * P.pow Fb (c * (a + b * t)) * F j κ (κ + 1) (σ * I.exp (2 * w t)) * e

/-- The derivative of `e^(j w) F^(c (a + b x)) ₂F₁(j, κ; κ + 1; σ e^(2 w))`. -/
theorem Hypergeometric2F1DerivativeLaws.hasDerivAt_exp_mul_pow_mul_hypergeometric_of_nonpos (H : Hypergeometric2F1DerivativeLaws I P F Off) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I)
    {j : ℤ} (hj : j ≤ 0) {κ γ σ ε Fb a b c t : 𝕜} {w : 𝕜 → 𝕜} (hκ : ¬IsNonpositiveInteger κ)
    (hγ : γ = κ + 1) (hw : HasDerivAt w ε t) (lF : I.lnDefined Fb)
    (e : ε * j + b * c * I.ln Fb = κ * (2 * ε)) :
    HasDerivAt (fun v => I.exp (j * w v) * P.pow Fb (c * (a + b * v)) *
        F j κ γ (σ * I.exp (2 * w v)))
      (κ * (2 * ε) * (I.exp (j * w t) * P.pow Fb (c * (a + b * t))) *
        P.pow (1 - σ * I.exp (2 * w t)) (-j)) t :=
  H.hasDerivAt_exp_mul_pow_mul_hypergeometric_on_domain A C hκ
    (.inr (isNonpositiveInteger_of_nonpos hj)) hγ hw lF e

/-- The derivative of `e^(j w) F^(c (a + b x)) ₂F₁(j, κ; κ + 1; σ e^(2 w))`. -/
theorem Hypergeometric2F1DerivativeLaws.hasDerivAt_exp_mul_pow_mul_hypergeometric (H : Hypergeometric2F1DerivativeLaws I P F Off) (A : PowerAlgebraLaws I P) (C : TrigAndExpLaws I)
    {j : ℤ} (hj : j < 0) {κ γ σ ε Fb a b c t : 𝕜} {w : 𝕜 → 𝕜} (hκ : ¬IsNonpositiveInteger κ)
    (hγ : γ = κ + 1) (hw : HasDerivAt w ε t) (lF : I.lnDefined Fb)
    (e : ε * j + b * c * I.ln Fb = κ * (2 * ε)) :
    HasDerivAt (fun v => I.exp (j * w v) * P.pow Fb (c * (a + b * v)) *
        F j κ γ (σ * I.exp (2 * w v)))
      (κ * (2 * ε) * (I.exp (j * w t) * P.pow Fb (c * (a + b * t))) *
        P.pow (1 - σ * I.exp (2 * w t)) (-j)) t :=
  H.hasDerivAt_exp_mul_pow_mul_hypergeometric_of_nonpos A C hj.le hκ hγ hw lF e

theorem Hypergeometric2F1DerivativeLaws.domain_of_negative_integer_parameter {j : ℤ} (hj : j < 0) {κ γ z : 𝕜} (hκ : ¬IsNonpositiveInteger κ)
    (hγ : γ = κ + 1) : Hypergeometric2F1Domain Off (j : 𝕜) κ γ z :=
  .inl ⟨hγ, hκ, .inr (isNonpositiveInteger_of_neg hj)⟩

theorem inv_half_add_inv_zpow [CharZero 𝕜] {E : 𝕜} (h : E ≠ 0) (j : ℤ) :
    ((E + E⁻¹) * 2⁻¹)⁻¹ ^ j = 2 ^ j * E ^ j * (1 + E ^ 2) ^ (-j) := by
  rw [show ((E + E⁻¹) * 2⁻¹)⁻¹ = 2 * E * (1 + E ^ 2)⁻¹ by
    rw [show (E + E⁻¹) * 2⁻¹ = (1 + E ^ 2) * (2 * E)⁻¹ by field_simp; ring, mul_inv, inv_inv]
    ring, mul_zpow, mul_zpow, inv_zpow, zpow_neg]

theorem inv_half_sub_inv_zpow [CharZero 𝕜] {E : 𝕜} (h : E ≠ 0) (j : ℤ) :
    ((E + -E⁻¹) * 2⁻¹)⁻¹ ^ j = (-2) ^ j * E ^ j * (1 - E ^ 2) ^ (-j) := by
  rw [show ((E + -E⁻¹) * 2⁻¹)⁻¹ = -2 * E * (1 - E ^ 2)⁻¹ by
    rw [show (E + -E⁻¹) * 2⁻¹ = (1 - E ^ 2) * (-2 * E)⁻¹ by field_simp; ring, mul_inv, inv_inv]
    ring, mul_zpow, mul_zpow, inv_zpow, zpow_neg]

end OSR.Toolkit
