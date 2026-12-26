module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.FactorSlope

/-! # Combining powers of two linear factors in inverse-function integrands. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

/-- To use the order `q` on the first base, either `q` is an integer already or a
nonintegral order `p` witnesses that the base supports every order. -/
def inverseLinearProductOrders : Condition := .or (.int (.var "q")) (.nint (.var "p"))

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- Transfer an order without changing the base. -/
theorem inverse_linear_order_defined (L : InterpretationLaws I P)
    (H : ∀ (u p q : K), P.powDefined u p → (¬ ∃ k : ℤ, p = k) → P.powDefined u q)
    {u p q : K} (h : P.powDefined u p) (hord : (∃ k : ℤ, q = k) ∨ ¬ ∃ k : ℤ, p = k) :
    P.powDefined u q := by
  rcases hord with ⟨k, rfl⟩ | hp
  · exact L.pow.int_defined _ _ (L.pow.ne_zero _ _ h)
  · exact H u p q h hp

theorem all_orders_of_noninteger_real (E : HeadInterpretation ℝ) (u p q : ℝ)
    (h : (PowerExtension.realWithHeads E).powDefined u p) (hp : ¬ ∃ k : ℤ, p = k) :
    (PowerExtension.realWithHeads E).powDefined u q :=
  .inl (h.elim id fun h => (hp h.2).elim)

theorem all_orders_of_noninteger_complex (E : HeadInterpretation ℂ) (u p q : ℂ)
    (h : (PowerExtension.complexWithHeads E).powDefined u p) (hp : ¬ ∃ k : ℤ, p = k) :
    (PowerExtension.complexWithHeads E).powDefined u q :=
  .inl (h.elim id fun h => (hp h.2).elim)

/-- A square root of the product prevents a branch mismatch on the first
factor when the second factor admits the target order. -/
def InverseLinearProductDomain (I : FieldInterpretation K) (P : PowerExtension I) : Prop :=
  ∀ d z q, I.lt 0 (d ^ 2) → (d + z) ≠ 0 → I.rootDefined ((d + z) * (d - z)) 2 →
    P.powDefined (d - z) q → P.powDefined (d + z) q

theorem InverseLinearProductDomain.real (E : HeadInterpretation ℝ) :
    InverseLinearProductDomain (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) := by
  intro d z q _ h0 hR hq
  rcases hq with hq | ⟨_, k, rfl⟩
  · have hR : 0 ≤ (d + z) * (d - z) := hR.2
    exact .inl (pos_of_mul_pos_left (lt_of_le_of_ne hR (Ne.symm (mul_ne_zero h0 hq.ne'))) hq.le)
  · exact .inr ⟨h0, k, rfl⟩

theorem InverseLinearProductDomain.complex (E : HeadInterpretation ℂ) :
    InverseLinearProductDomain (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) := by
  intro d z q hd h0 hR hq
  rcases hq with hq | ⟨_, k, rfl⟩
  · refine .inl ?_
    by_contra hc
    have hi : (d + z).im = 0 := by
      by_contra h
      exact hc (.inr h)
    have hr : (d + z).re ≤ 0 := le_of_not_gt fun h => hc (.inl h)
    have hd0 : d.im = 0 := by
      have h3 : (0 : ℝ) = (d ^ 2).im := by simpa using hd.1.symm.trans hd.2.1.symm
      have h4 : (0 : ℝ) < (d ^ 2).re := by simpa using hd.2.2
      simp only [pow_two, Complex.mul_im, Complex.mul_re] at h3 h4
      have h5 : d.re * d.im = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h | h
      · rw [h] at h4
        nlinarith [mul_self_nonneg d.im]
      · exact h
    have hz0 : z.im = 0 := by simpa [Complex.add_im, hd0] using hi
    have hj : (d - z).im = 0 := by simp [hd0, hz0]
    have hk := hq.resolve_right (not_not.2 hj)
    have hR : ((d + z) * (d - z)) ∈ Complex.slitPlane := hR.2.resolve_right (mul_ne_zero h0 (Complex.slitPlane_ne_zero hq))
    simp only [Complex.slitPlane, Set.mem_ofPred_eq, Complex.mul_im, Complex.mul_re, hi, hj,
      mul_zero, zero_mul, add_zero, sub_zero, ne_eq, not_true_eq_false, or_false] at hR
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hr hk.le)) hR
  · exact .inr ⟨h0, k, rfl⟩

/-- The phase-preserving factor for the arcsinh rewrites has derivative zero.
The powers of the two linear bases and of the quadratic are taken separately. -/
theorem arcsinh_linear_product_factor (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I)
    {d e f g c q t : K} (h1 : e * f + d * g = 0) (h2 : c ^ 2 * d ^ 2 + e ^ 2 = 0)
    (hf : I.fnDefined .arcsinh (c * t)) (hU : P.powDefined (d + e * t) q)
    (hV : P.powDefined (f + g * t) q) :
    P.powDefined (1 + c ^ 2 * t ^ 2) q ∧
    HasDerivAt (fun v => P.pow (d + e * v) q * P.pow (f + g * v) q *
      (P.pow (1 + c ^ 2 * v ^ 2) q)⁻¹) 0 t := by
  have U0 := L.pow.ne_zero _ _ hU
  have V0 := L.pow.ne_zero _ _ hV
  have d0 : d ≠ 0 := fun h => U0 (by
    have e0 : e = 0 := by simpa [h] using h2
    rw [h, e0]
    ring)
  obtain ⟨hr, Z0⟩ := ic.arcsinh_root _ hf
  rw [show 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 by ring] at hr Z0
  have hZ := L.root_pow _ q hr Z0
  have sU : HasLogarithmicDerivativeAt (fun v => d + e * v) (e * (d + e * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul e).const_add d) U0
  have sV : HasLogarithmicDerivativeAt (fun v => f + g * v) (g * (f + g * t)⁻¹) t :=
    .of_deriv (by simpa using ((hasDerivAt_id' t).const_mul g).const_add f) V0
  have sZ : HasLogarithmicDerivativeAt (fun v => 1 + c ^ 2 * v ^ 2) (2 * c ^ 2 * t * (1 + c ^ 2 * t ^ 2)⁻¹) t :=
    .of_deriv ((((hasDerivAt_pow 2 t).const_mul (c ^ 2)).const_add 1).congr_deriv (by push_cast; ring)) Z0
  have key : (e * (f + g * t) + g * (d + e * t)) * (1 + c ^ 2 * t ^ 2) -
      2 * c ^ 2 * t * ((d + e * t) * (f + g * t)) = 0 := by
    refine (mul_eq_zero.1 (?_ : d * _ = 0)).resolve_left d0
    linear_combination (d * (1 - c ^ 2 * t ^ 2) + 2 * t * e) * h1 - 2 * t * f * h2
  have slope : e * (d + e * t)⁻¹ + g * (f + g * t)⁻¹ + -(2 * c ^ 2 * t * (1 + c ^ 2 * t ^ 2)⁻¹) = 0 := by
    generalize (d + e * t) = u at *
    generalize (f + g * t) = v at *
    generalize (1 + c ^ 2 * t ^ 2) = z at *
    field_simp
    linear_combination key
  exact ⟨hZ, (((sU.pow L hU).mul (sV.pow L hV)).mul (sZ.pow L hZ).inv).hasDerivAt_zero
    (by linear_combination q * slope)⟩

end OSR.Toolkit
