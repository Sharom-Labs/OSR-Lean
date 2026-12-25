module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.RootQuotient

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The two normalized factors of an even quartic, for `q² = b² - 4ac`. -/
theorem quartic_unit_factors {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b c q : 𝕜} (ha : a ≠ 0) (hc : c ≠ 0) (hq : q ^ 2 = b ^ 2 + -1 * 4 * a * c) :
    b + -1 * q ≠ 0 ∧ b + q ≠ 0 ∧ ∀ x,
      a + b * x ^ 2 + c * x ^ 4 = a * ((1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹) * (1 + 2 * c * x ^ 2 * (b + q)⁻¹)) := by
  have h : (b + -1 * q) * (b + q) = 4 * (a * c) := by linear_combination -hq
  have h0 : (b + -1 * q) * (b + q) ≠ 0 := h ▸ mul_ne_zero (by norm_num) (mul_ne_zero ha hc)
  obtain ⟨hm, hp⟩ := mul_ne_zero_iff.1 h0
  refine ⟨hm, hp, fun x => ?_⟩
  simp only [neg_one_mul, ← sub_eq_add_neg] at hm h ⊢
  field_simp [hm, hp]
  linear_combination (b * x ^ 2 + c * x ^ 4) * h

/-- The absolute square roots of both factors give a constant ratio to the positive square root of the quartic. -/
theorem sqrt_abs_mul_sqrt_abs_mul_inv_sqrt_of_pos {T a u v : ℝ} (h : T = a * (u * v)) (hT : 0 < T) :
    0 < |u| ∧ 0 < |v| ∧ Real.sqrt |u| * Real.sqrt |v| * (Real.sqrt T)⁻¹ = (Real.sqrt |a|)⁻¹ := by
  have a0 : a ≠ 0 := fun z => hT.ne' (by rw [h, z]; ring)
  have u0 : u ≠ 0 := fun z => hT.ne' (by rw [h, z]; ring)
  have v0 : v ≠ 0 := fun z => hT.ne' (by rw [h, z]; ring)
  refine ⟨abs_pos.2 u0, abs_pos.2 v0, ?_⟩
  have e : T = |a| * (|u| * |v|) := by rw [← abs_mul, ← abs_mul, ← h, abs_of_pos hT]
  have h1 := (Real.sqrt_pos.2 (abs_pos.2 a0)).ne'
  have h2 := (Real.sqrt_pos.2 (abs_pos.2 u0)).ne'
  have h3 := (Real.sqrt_pos.2 (abs_pos.2 v0)).ne'
  rw [e, Real.sqrt_mul (abs_nonneg a), Real.sqrt_mul (abs_nonneg u)]
  field_simp

/-- For `W = k U V`, the defined ratio `√U √V / √W` has locally constant square `1/k`.
The actual ratio, not a chosen square root of `1/k`, is locally constant. -/
theorem InterpretationLaws.hasDerivAt_root_product_div_root_eq_zero {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {U V W : 𝕜 → 𝕜} {du dv dw k t : 𝕜} (hk : k ≠ 0)
    (hu : HasDerivAt U du t) (hv : HasDerivAt V dv t) (hw : HasDerivAt W dw t)
    (hU : I.rootDefined (U t) 2) (hV : I.rootDefined (V t) 2) (hW : I.rootDefined (W t) 2)
    (w0 : W t ≠ 0) (fac : ∀ x, W x = k * (U x * V x)) :
    HasDerivAt (fun x => I.root (U x) 2 * I.root (V x) 2 * (I.root (W x) 2)⁻¹) 0 t := by
  have u0 : U t ≠ 0 := fun h => w0 (by rw [fac, h, zero_mul, mul_zero])
  have v0 : V t ≠ 0 := fun h => w0 (by rw [fac, h, mul_zero, mul_zero])
  have dU := L.hasDerivAt_root_comp hu hU u0
  have dV := L.hasDerivAt_root_comp hv hV v0
  have dW := L.hasDerivAt_root_comp hw hW w0
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  have hC := (dU.1.continuousAt.mul dV.1.continuousAt).mul (dW.1.continuousAt.inv₀ wR)
  have hsq : ∀ᶠ x in 𝓝 t, (I.root (U x) 2 * I.root (V x) 2 * (I.root (W x) 2)⁻¹) ^ 2 = k⁻¹ := by
    filter_upwards [dU.2, dV.2, dW.2, hu.continuousAt.eventually_ne u0, hv.continuousAt.eventually_ne v0] with x u v w ux vx
    rw [mul_pow, mul_pow, inv_pow, L.root_sq _ u, L.root_sq _ v, L.root_sq _ w, fac, mul_inv]
    rw [mul_comm k⁻¹, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero ux vx), one_mul]
  exact (hasDerivAt_const t (I.root (U t) 2 * I.root (V t) 2 * (I.root (W t) 2)⁻¹)).congr_of_eventuallyEq
    (eventually_const_of_sq hC (inv_ne_zero hk) hsq)

/-- A square-root radicand over ℂ is in the slit plane or is zero. -/
theorem complex_root_two_defined_iff (E : HeadInterpretation ℂ) (z : ℂ) :
    (FieldInterpretation.complex.withHeadInterpretation E).rootDefined z 2 ↔ z ∈ Complex.slitPlane ∨ z = 0 :=
  and_iff_right intValue_complex_two

theorem hasDerivAt_quartic_unit_factor (c s t : ℂ) :
    HasDerivAt (fun x => 1 + 2 * c * x ^ 2 * s) (2 * c * (2 * t) * s) t := by
  apply ((((hasDerivAt_pow 2 t).const_mul (2 * c)).mul_const s).const_add 1).congr_deriv
  norm_num

theorem hasDerivAt_even_quartic (a b c t : ℂ) :
    HasDerivAt (fun x => a + b * x ^ 2 + c * x ^ 4) (b * (2 * t) + c * (4 * t ^ 3)) t := by
  apply ((((hasDerivAt_pow 2 t).const_mul b).const_add a).add ((hasDerivAt_pow 4 t).const_mul c)).congr_deriv
  norm_num

end OSR.Toolkit
