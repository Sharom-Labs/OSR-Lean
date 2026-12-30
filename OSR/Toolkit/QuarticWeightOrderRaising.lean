module

public import OSR.Toolkit.ReductionGivenDerivative
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit

@[expose] public section

/-! # Raising a quadratic weight without a quartic resultant

The formulas differentiate at the source point and use the same branch of the
quadratic power and the same square root of the quartic. For nonzero intercept
multiply the shifted weight by `x`; with zero intercept divide by `x`, which
is nonzero at every point where the original quadratic power is defined.
-/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {K : Type} [NontriviallyNormedField K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

/-- At a nonzero intercept, the product rule isolates the original power
without factoring the quartic or evaluating it at a root of the quadratic. -/
theorem PowerDerivativeLaws.raise_quadratic_weight (L : PowerDerivativeLaws I P)
    {H : K → K} {H' d e q t : K}
    (hH : HasDerivAt H H' t) (hD : P.powDefined (d + e*t^2) q) :
    HasDerivAt (fun x => x * H x * P.pow (d + e*x^2) (q+1))
      (-(2*d*(q+1)) * (P.pow (d+e*t^2) q * H t) +
        P.pow (d+e*t^2) (q+1) * ((2*q+3)*H t + t*H')) t := by
  have hD0 := L.ne_zero _ _ hD
  have hquad : HasDerivAt (fun x : K => d + e*x^2) (2*e*t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul e).const_add d using 1
    ring
  have hpow := hasDerivAt_pow_add_one L (f := fun x => d + e*x^2) hD hquad
  have hshift : P.pow (d+e*t^2) (q+1) = P.pow (d+e*t^2) q * (d+e*t^2) := by
    exact L.pow_add_one q hD0
  refine (((hasDerivAt_id' t).fun_mul hH).fun_mul hpow).congr_deriv ?_
  rw [hshift]
  ring

/-- If the intercept is zero, regularity of the source power guarantees
that the new `x` divisor is nonzero. The derivative again raises the order. -/
theorem PowerDerivativeLaws.raise_homogeneous_quadratic_weight (L : PowerDerivativeLaws I P)
    {H : K → K} {H' e q t : K}
    (hH : HasDerivAt H H' t) (hD : P.powDefined (e*t^2) q) :
    HasDerivAt (fun x => H x / x * P.pow (e*x^2) (q+1))
      (2*e*(q+1) * (P.pow (e*t^2) q * H t) +
        P.pow (e*t^2) (q+1) * (H'/t-H t/t^2)) t := by
  have hD0 := L.ne_zero _ _ hD
  have ht : t ≠ 0 := fun h => hD0 (by simp [h])
  have hquad : HasDerivAt (fun x : K => e*x^2) (2*e*t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul e using 1
    ring
  have hpow := hasDerivAt_pow_add_one L (f := fun x => e*x^2) hD hquad
  have hshift : P.pow (e*t^2) (q+1) = P.pow (e*t^2) q * (e*t^2) := by
    exact L.pow_add_one q hD0
  refine ((hH.fun_div (hasDerivAt_id' t) ht).fun_mul hpow).congr_deriv ?_
  rw [hshift]
  field_simp [ht]; ring

/-- A polynomial weight over the original square root. The logarithmic
factor `Q'/(2*Q)` is meaningful because the source divides by the root. -/
theorem deriv_polynomial_over_root
    (hsq' : ∀ u, I.rootDefined u 2 → I.root u 2 ^ 2 = u)
    (hroot : ∀ u, I.rootDefined u 2 → u ≠ 0 →
      HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    {N Q : K → K} {N' Q' t : K} (hN : HasDerivAt N N' t) (hQ : HasDerivAt Q Q' t)
    (hS : I.rootDefined (Q t) 2) (hS0 : I.root (Q t) 2 ≠ 0) :
    HasDerivAt (fun x => N x / I.root (Q x) 2)
      ((N' - N t * (Q' / (2 * Q t))) / I.root (Q t) 2) t := by
  have hsq := hsq' _ hS
  have hQ0 : Q t ≠ 0 := by rw [← hsq]; exact pow_ne_zero _ hS0
  have hR := (hroot _ hS hQ0).comp t hQ
  refine (hN.fun_div hR hS0).congr_deriv ?_
  simp only [Function.comp_apply]
  generalize I.root (Q t) 2 = S at hsq hS0 ⊢
  rw [← hsq]
  field_simp [hS0]

/-- Even polynomial differentiation scales the same three coefficients
already read by the literal `Coeff` heads in both rules. -/
theorem hasDerivAt_even_quartic (a b c t : K) :
    HasDerivAt (fun x : K => a + b*x^2 + c*x^4) (2*b*t + 4*c*t^3) t := by
  have h := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  convert h.fun_add (((hasDerivAt_id' t).pow 4).const_mul c) using 1
  ring

/-- The two divisors suffice whenever the source order is not `-1`.
For `d=0` the source necessarily has nonzero slope. -/
theorem PowerDerivativeLaws.quadratic_order_raising_charts [CharZero K] (L : PowerDerivativeLaws I P)
    {d e q t : K} (hq : q + 1 ≠ 0) (hD : P.powDefined (d+e*t^2) q) :
    2*d*(q+1) ≠ 0 ∨ (d = 0 ∧ 2*e*(q+1) ≠ 0) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have he : e ≠ 0 := fun hz => L.ne_zero _ _ hD (by simp [hz])
    exact .inr ⟨rfl, mul_ne_zero (mul_ne_zero two_ne_zero he) hq⟩
  · exact .inl (mul_ne_zero (mul_ne_zero two_ne_zero hd) hq)

/-- Multiply a product-rule identity by the reciprocal of its nonzero
coefficient. This is the same last step in both order-raising charts. -/
theorem recovered_from_raised_derivative {s F R Δ : K} (hs : s ≠ 0) (h : Δ = s*F+R) :
    (1/s)*Δ + ((-1)/s)*R = F := by
  rw [h]
  field_simp [hs]; ring

/-- A zero resultant at a regular source occurs in both the binomial and
trinomial rows: set `b=0`, `a=-1`, `c=d=e=1`, and take `x=2`. -/
theorem quartic_order_raising_sample :
    let a : ℝ := -1
    let c : ℝ := 1
    let d : ℝ := 1
    let e : ℝ := 1
    c*d^2 + a*e^2 = 0 ∧
      ∀ᶠ x in nhds (2 : ℝ), 0 < d + e*x^2 ∧ 0 < a + c*x^4 := by
  refine ⟨by norm_num, ?_⟩
  have hQ : ∀ᶠ x : ℝ in nhds 2, 0 < -1 + x^4 :=
    (show ContinuousAt (fun x : ℝ => -1 + x^4) 2 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  filter_upwards [hQ] with x hx
  exact ⟨add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_one (sq_nonneg x)), by simpa using hx⟩

end OSR.Toolkit
