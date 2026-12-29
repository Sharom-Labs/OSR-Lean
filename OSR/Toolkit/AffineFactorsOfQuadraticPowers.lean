module

public import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# Products of powers at two affine roots

Integer shifts keep the powers on their original branches. The product rule
uses the factorization only to simplify polynomial derivative coefficients;
no product of fractional powers is replaced by a power of a product.
-/


namespace OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Differentiate three separate powers without joining their principal values.
When the third base is proportional to the product of the first two, the
third order contributes to each of the two affine orders. -/
theorem PowerDerivativeLaws.hasDerivAt_affine_factor_powers (K : PowerDerivativeLaws I P)
    {d e f g k m n p t : 𝕜}
    (hu : P.powDefined (d + e * t) m) (hv : P.powDefined (f + g * t) n)
    (hq : P.powDefined (k * ((d + e * t) * (f + g * t))) p) :
    HasDerivAt
      (fun x => P.pow (d + e * x) m * P.pow (f + g * x) n *
        P.pow (k * ((d + e * x) * (f + g * x))) p)
      ((m + p) * e * (P.pow (d + e * t) (m - 1) * P.pow (f + g * t) n *
        P.pow (k * ((d + e * t) * (f + g * t))) p) +
       (n + p) * g * (P.pow (d + e * t) m * P.pow (f + g * t) (n - 1) *
        P.pow (k * ((d + e * t) * (f + g * t))) p)) t := by
  have U := ((hasDerivAt_id' t).const_mul e).const_add d
  have V := ((hasDerivAt_id' t).const_mul g).const_add f
  have DU := K.hasDerivAt_comp (f := fun x => d + e * x) hu U
  have DV := K.hasDerivAt_comp (f := fun x => f + g * x) hv V
  have DQ := K.hasDerivAt_comp (f := fun x => k * ((d + e * x) * (f + g * x))) hq
    ((U.mul V).const_mul k)
  convert (DU.mul DV).mul DQ using 1
  simp only [Pi.mul_apply]

  rw [K.pow_eq_sub_one_mul m (K.ne_zero _ _ hu),
    K.pow_eq_sub_one_mul n (K.ne_zero _ _ hv), K.pow_eq_sub_one_mul p (K.ne_zero _ _ hq)]
  ring

/-- The coefficient tests at the first affine root and at the second one
identify the quadratic as a scalar multiple of the affine product. -/
theorem quadratic_eq_affine_factors {a b c d e f g : 𝕜}
    (he : e ≠ 0) (hg : g ≠ 0)
    (h₁ : c * d ^ 2 - b * d * e + a * e ^ 2 = 0)
    (h₂ : b * e * g - c * d * g - c * e * f = 0) (x : 𝕜) :
    a + b * x + c * x ^ 2 = c / (e * g) * ((d + e * x) * (f + g * x)) := by
  have hb : b * (e * g) = c * (d * g + e * f) := by linear_combination h₂
  have ha : a * (e * g) = c * d * f := by
    apply mul_right_cancel₀ he
    linear_combination g * h₁ + d * h₂
  -- Clear the one nonzero parameter product without changing the power bases.
  field_simp [he, hg]
  linear_combination ha + x * hb

/-- At effective affine orders `0` and `-2`, raising the second written
power gives the primitive without dividing by a root mismatch. -/
theorem PowerDerivativeLaws.primitive_at_two_affine_roots (K : PowerDerivativeLaws I P)
    {d e f g k m n p t : 𝕜}
    (hg : g ≠ 0) (hm : m + p = 0) (hn : n + p + 1 = -1)
    (hu : P.powDefined (d + e * t) m) (hv : P.powDefined (f + g * t) n)
    (hq : P.powDefined (k * ((d + e * t) * (f + g * t))) p) :
    HasDerivAt
      (fun x => -(g⁻¹) * (P.pow (d + e * x) m * P.pow (f + g * x) (n + 1) *
        P.pow (k * ((d + e * x) * (f + g * x))) p))
      (P.pow (d + e * t) m * P.pow (f + g * t) n *
        P.pow (k * ((d + e * t) * (f + g * t))) p) t := by
  have H := (K.hasDerivAt_affine_factor_powers hu (K.defined_add_one hv) hq).const_mul (-(g⁻¹))
  have hₙ : n + 1 + p = -1 := by linear_combination hn
  rw [hm, hₙ, add_sub_cancel_right] at H
  convert H using 1
  simp only [zero_mul, zero_add, neg_one_mul]
  field_simp [hg]

/-- Raising only the first affine order gives a one-residual recurrence.
The residual lowers the second order and does not divide by a root mismatch. -/
theorem PowerDerivativeLaws.reduction_at_two_affine_roots (K : PowerDerivativeLaws I P)
    {d e f g k m n p t : 𝕜} {J : 𝕜 → 𝕜}
    (he : e ≠ 0) (hm : m + p + 1 ≠ 0)
    (hu : P.powDefined (d + e * t) m) (hv : P.powDefined (f + g * t) n)
    (hq : P.powDefined (k * ((d + e * t) * (f + g * t))) p)
    (hj : HasDerivAt J (P.pow (d + e * t) (m + 1) * P.pow (f + g * t) (n - 1) *
        P.pow (k * ((d + e * t) * (f + g * t))) p) t) :
    HasDerivAt
      (fun x => (e * (m + p + 1))⁻¹ *
        (P.pow (d + e * x) (m + 1) * P.pow (f + g * x) n *
          P.pow (k * ((d + e * x) * (f + g * x))) p - (n + p) * g * J x))
      (P.pow (d + e * t) m * P.pow (f + g * t) n *
        P.pow (k * ((d + e * t) * (f + g * t))) p) t := by
  have H := K.hasDerivAt_affine_factor_powers (K.defined_add_one hu) hv hq
  have ho : m + 1 + p = m + p + 1 := by ring
  rw [ho, add_sub_cancel_right] at H
  convert (H.sub (hj.const_mul ((n + p) * g))).const_mul ((e * (m + p + 1))⁻¹) using 1
  simp only [mul_comm (m + p + 1) e, add_sub_cancel_right]
  field_simp [he, hm]

end OSR.FractionalPower
