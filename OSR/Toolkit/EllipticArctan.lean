module

public import OSR.Heads.EllipticE
public import OSR.Toolkit.BranchCuts
import OSR.SymDeriv
import OSR.Toolkit.Elliptic
import OSR.Toolkit.RewrittenFunctions
import OSR.Toolkit.RootQuotient

@[expose] public section
noncomputable section

/-! # Complex elliptic amplitudes built from arctangent

The amplitude and the elliptic kernel each have a cut. Their algebraic radicands
can be tested separately, without replacing a product of principal roots by a
root of the product.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.Heads Filter Topology

private theorem cos_complex_arctan {y : ℂ} (hy : 1 + y ^ 2 ∈ Complex.slitPlane) :
    Complex.cos (Complex.arctan y) = (ComplexFunctions.sqrt (1 + y ^ 2))⁻¹ := by
  let E := (HeadInterpretation.none : HeadInterpretation ℂ)
  have C := EllipticIntegralDerivativeLaws.complex E
  have h := C.half_arctan y ⟨intValue?_two_complex, Or.inl hy⟩ (Complex.slitPlane_ne_zero hy)
  change 1 - 2 * Complex.sin (2⁻¹ * Complex.arctan y) ^ 2 = _ at h
  have hc := Complex.cos_two_mul (2⁻¹ * Complex.arctan y)
  rw [show (2 : ℂ) * (2⁻¹ * Complex.arctan y) = Complex.arctan y by ring] at hc
  calc
    _ = 1 - 2 * Complex.sin (2⁻¹ * Complex.arctan y) ^ 2 := by
      linear_combination hc + 2 * Complex.sin_sq_add_cos_sq (2⁻¹ * Complex.arctan y)
    _ = _ := h

/-- The elliptic radicand in the single-angle substitution is rational in `y²`. -/
theorem sin_sq_complex_arctan {y : ℂ} (hy : 1 + y ^ 2 ∈ Complex.slitPlane) :
    Complex.sin (Complex.arctan y) ^ 2 = y ^ 2 / (1 + y ^ 2) := by
  have h := Complex.sin_sq_add_cos_sq (Complex.arctan y)
  rw [cos_complex_arctan hy, inv_pow, SymbolicDerivative.FnC.sqrt_sq] at h
  rw [eq_sub_of_add_eq h]
  field_simp [Complex.slitPlane_ne_zero hy]
  ring

/-- The elliptic radicand in the double-angle substitution is rational in `y²`. -/
theorem sin_sq_two_mul_complex_arctan {y : ℂ} (hy : 1 + y ^ 2 ∈ Complex.slitPlane) :
    Complex.sin (2 * Complex.arctan y) ^ 2 = 4 * y ^ 2 / (1 + y ^ 2) ^ 2 := by
  rw [Complex.sin_two_mul, mul_pow, mul_pow, sin_sq_complex_arctan hy,
    cos_complex_arctan hy, inv_pow, SymbolicDerivative.FnC.sqrt_sq]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- Compose a complex arctangent with any differentiable argument, off the cut. -/
theorem hasDerivAt_complex_arctan_of_mem_slitPlane {g : ℂ → ℂ} {g' t : ℂ}
    (hg : HasDerivAt g g' t) (ht : 1 + g t ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun x => Complex.arctan (g x)) ((1 + g t ^ 2)⁻¹ * g') t := by
  let E := (HeadInterpretation.none : HeadInterpretation ℂ)
  have C := EllipticIntegralDerivativeLaws.complex E
  exact (C.arctan (g t) ⟨intValue?_two_complex, Or.inl ht⟩ (Complex.slitPlane_ne_zero ht)).2.comp t hg

/-- The square is constant, so the actual principal-root prefactor is locally constant. -/
theorem hasDerivAt_complex_scaled_root_quotient {u v W : ℂ → ℂ} {k t : ℂ}
    (hk : k ≠ 0) (hu : ContinuousAt u t) (hv : ContinuousAt v t) (hW : ContinuousAt W t)
    (sv : v t ∈ Complex.slitPlane) (sW : W t ∈ Complex.slitPlane)
    (fac : ∀ᶠ x in 𝓝 t, W x = k * u x ^ 2 * v x) :
    HasDerivAt (fun x => u x * ComplexFunctions.sqrt (v x) * (ComplexFunctions.sqrt (W x))⁻¹) 0 t := by
  let κ := fun x => u x * ComplexFunctions.sqrt (v x) * (ComplexFunctions.sqrt (W x))⁻¹
  have cont (z : ℂ) (hz : z ∈ Complex.slitPlane) : ContinuousAt ComplexFunctions.sqrt z :=
    continuousAt_cpow_const hz
  have hκ : ContinuousAt κ t :=
    (hu.mul ((cont _ sv).comp hv)).mul (((cont _ sW).comp hW).inv₀ (sqrt_ne_zero_of_mem_slitPlane sW))
  have hsq : ∀ᶠ x in 𝓝 t, κ x ^ 2 = k⁻¹ := by
    filter_upwards [fac, hW.eventually (Complex.isOpen_slitPlane.mem_nhds sW)] with x hx hS
    have h0 := Complex.slitPlane_ne_zero hS
    have h1 : u x ^ 2 * v x ≠ 0 := fun hz => h0 (by rw [hx, mul_assoc, hz, mul_zero])
    dsimp only [κ]
    rw [mul_pow, mul_pow, inv_pow, SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq, hx]
    rw [show k * u x ^ 2 * v x = k * (u x ^ 2 * v x) by ring, mul_inv,
      mul_comm k⁻¹, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
  exact (hasDerivAt_const t (κ t)).congr_of_eventuallyEq (eventually_const_of_sq hκ (inv_ne_zero hk) hsq)

/-- For the single-angle substitution the printed quotient of three principal roots is
locally constant. The derivative retains the actual roots of `A` and `B`. -/
theorem hasDerivAt_elliptic_single_arctan_with_prefactor {y A B V : ℂ → ℂ} {y' t m a c : ℂ}
    (ha : a ≠ 0) (hc : c ≠ 0) (hm : m ≠ 1) (hy : HasDerivAt y y' t)
    (hA : ContinuousAt A t) (hB : ContinuousAt B t) (hV : ContinuousAt V t)
    (hys : 1 + y t ^ 2 ∈ Complex.slitPlane) (hAs : A t ∈ Complex.slitPlane)
    (hBs : B t ∈ Complex.slitPlane) (hVs : V t ∈ Complex.slitPlane)
    (hv : V t = 1 - m * (y t ^ 2 / (1 + y t ^ 2)))
    (he : ∀ᶠ x in 𝓝 t, A x = (a / c) * (B x * V x) ∧ B x = c * (1 + y x ^ 2)) :
    ComplexEllipticFDomain (Complex.arctan (y t)) m ∧
    HasDerivAt (fun x => (ComplexFunctions.sqrt (A x) *
      (ComplexFunctions.sqrt (B x) * ComplexFunctions.sqrt (V x))⁻¹) *
      complexEllipticE (Complex.arctan (y x)) m)
      (c * y' * ComplexFunctions.sqrt (A t) * (B t * ComplexFunctions.sqrt (B t))⁻¹) t := by
  let κ := fun x => ComplexFunctions.sqrt (A x) *
    (ComplexFunctions.sqrt (B x) * ComplexFunctions.sqrt (V x))⁻¹
  have hcA : ContinuousAt (fun x => ComplexFunctions.sqrt (A x)) t :=
    (continuousAt_cpow_const hAs).comp hA
  have hcB : ContinuousAt (fun x => ComplexFunctions.sqrt (B x)) t :=
    (continuousAt_cpow_const hBs).comp hB
  have hcV : ContinuousAt (fun x => ComplexFunctions.sqrt (V x)) t :=
    (continuousAt_cpow_const hVs).comp hV
  have hB0 := sqrt_ne_zero_of_mem_slitPlane hBs
  have hV0 := sqrt_ne_zero_of_mem_slitPlane hVs
  have hκ : ContinuousAt κ t := hcA.mul ((hcB.mul hcV).inv₀ (mul_ne_zero hB0 hV0))
  have hsq : ∀ᶠ x in 𝓝 t, κ x ^ 2 = a / c := by
    filter_upwards [he, hB.eventually (Complex.isOpen_slitPlane.mem_nhds hBs),
      hV.eventually (Complex.isOpen_slitPlane.mem_nhds hVs)] with x hx hb hv
    dsimp only [κ]
    rw [mul_pow, inv_pow, mul_pow, SymbolicDerivative.FnC.sqrt_sq,
      SymbolicDerivative.FnC.sqrt_sq, SymbolicDerivative.FnC.sqrt_sq, hx.1, mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero (Complex.slitPlane_ne_zero hb) (Complex.slitPlane_ne_zero hv)), mul_one]
  have dκ : HasDerivAt κ 0 t := (hasDerivAt_const t (κ t)).congr_of_eventuallyEq
    (eventually_const_of_sq hκ (div_ne_zero ha hc) hsq)
  have hs : 1 - m * Complex.sin (Complex.arctan (y t)) ^ 2 = V t := by
    rw [sin_sq_complex_arctan hys, hv]
  have hd : ComplexEllipticFDomain (Complex.arctan (y t)) m := ⟨hs ▸ hVs, fun h => (hm h).elim⟩
  refine ⟨hd, (dκ.mul ((hasDerivAt_complexEllipticE hd.1).comp t
    (hasDerivAt_complex_arctan_of_mem_slitPlane hy hys))).congr_deriv ?_⟩
  have hU : 1 + y t ^ 2 = B t / c := (eq_div_iff hc).2 (by rw [he.self_of_nhds.2]; ring)
  simp only [Function.comp_apply, hs, zero_mul, zero_add, hU]

  dsimp only [κ]
  field_simp [hc, Complex.slitPlane_ne_zero hBs, hB0, hV0]

/-- The double-angle derivative with the printed principal-root prefactor. -/
theorem hasDerivAt_elliptic_double_arctan_with_prefactor {y A V : ℂ → ℂ} {y' t m k : ℂ}
    (hk : k ≠ 0) (hm : m ≠ 1) (hy : HasDerivAt y y' t) (hA : ContinuousAt A t)
    (hV : ContinuousAt V t) (hys : 1 + y t ^ 2 ∈ Complex.slitPlane)
    (hAs : A t ∈ Complex.slitPlane) (hVs : V t ∈ Complex.slitPlane)
    (hv : V t = 1 - m * (4 * y t ^ 2 / (1 + y t ^ 2) ^ 2))
    (he : ∀ᶠ x in 𝓝 t, A x = k * (1 + y x ^ 2) ^ 2 * V x) :
    ComplexEllipticFDomain (2 * Complex.arctan (y t)) m ∧
    HasDerivAt (fun x => ((1 + y x ^ 2) * ComplexFunctions.sqrt (V x) * (ComplexFunctions.sqrt (A x))⁻¹) *
      complexEllipticF (2 * Complex.arctan (y x)) m) (2 * y' * (ComplexFunctions.sqrt (A t))⁻¹) t ∧
    HasDerivAt (fun x => ((1 + y x ^ 2) * ComplexFunctions.sqrt (V x) * (ComplexFunctions.sqrt (A x))⁻¹) *
      complexEllipticE (2 * Complex.arctan (y x)) m) (2 * y' * V t * (ComplexFunctions.sqrt (A t))⁻¹) t := by
  have hs : 1 - m * Complex.sin (2 * Complex.arctan (y t)) ^ 2 = V t := by
    rw [sin_sq_two_mul_complex_arctan hys, hv]
  have hd : ComplexEllipticFDomain (2 * Complex.arctan (y t)) m := ⟨hs ▸ hVs, fun h => (hm h).elim⟩
  have h0 := Complex.slitPlane_ne_zero hys
  have hz := sqrt_ne_zero_of_mem_slitPlane hVs
  have du := (hasDerivAt_complex_arctan_of_mem_slitPlane hy hys).const_mul 2
  have hU : ContinuousAt (fun x => 1 + y x ^ 2) t := continuousAt_const.add (hy.continuousAt.pow 2)
  have dκ := hasDerivAt_complex_scaled_root_quotient hk hU hV hA hVs hAs he
  have dF := (hasDerivAt_complexEllipticF hd).comp t du
  have dE := (hasDerivAt_complexEllipticE hd.1).comp t du
  refine ⟨hd, (dκ.fun_mul dF).congr_deriv ?_, (dκ.fun_mul dE).congr_deriv ?_⟩
  · simp only [Function.comp_apply, hs, zero_mul, zero_add]
    field_simp
  · simp only [Function.comp_apply, hs, zero_mul, zero_add]
    calc
      _ = 2 * y' * ComplexFunctions.sqrt (V t) ^ 2 * (ComplexFunctions.sqrt (A t))⁻¹ := by
        field_simp
      _ = _ := by rw [SymbolicDerivative.FnC.sqrt_sq]

/-- Unless `m = 0`, the single-angle radicand has nonzero derivative near every point off its poles. -/
theorem single_arctan_radicand_hasNonzeroDerivativeNear {m q t : ℂ} (hm : m ≠ 0) (hq : q ≠ 0)
    (hU : ∀ᶠ x in 𝓝 t, 1 + (q * x) ^ 2 ≠ 0) :
    HasNonzeroDerivativeNear t fun x => 1 - m * ((q * x) ^ 2 / (1 + (q * x) ^ 2)) := by
  refine ⟨fun x => -(2 * m * q ^ 2 * x) / (1 + (q * x) ^ 2) ^ 2, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hU,
    eventually_ne_zero_linear_of_or (a := (0 : ℂ)) (b := 1) (.inr one_ne_zero) t] with x hx hx0
  simp only [zero_add, one_mul] at hx0
  refine ⟨?_, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm)
    (pow_ne_zero _ hq)) hx0)) (pow_ne_zero _ hx)⟩
  have d2 := ((hasDerivAt_id' x).const_mul q).fun_pow 2
  refine (((d2.div (d2.const_add 1) hx).const_mul m).const_sub 1).congr_deriv ?_
  field_simp [hx]
  ring

/-- The rational elliptic radicand of the double-angle substitution varies off its poles. -/
theorem double_arctan_radicand_hasNonzeroDerivativeNear {m q t : ℂ} (hm : m ≠ 0) (hq : q ≠ 0)
    (hU : ∀ᶠ x in 𝓝 t, 1 + (q * x) ^ 2 ≠ 0) :
    HasNonzeroDerivativeNear t fun x => 1 - m * (4 * (q * x) ^ 2 / (1 + (q * x) ^ 2) ^ 2) := by
  refine ⟨fun x => 8 * m * q ^ 2 * x * ((q * x) ^ 2 - 1) / (1 + (q * x) ^ 2) ^ 3, ?_⟩
  have h1 := eventually_ne_zero_square_of_or (a := (-1 : ℂ)) (b := q ^ 2) (.inl (by norm_num)) t
  filter_upwards [nhdsWithin_le_nhds hU, h1,
    eventually_ne_zero_linear_of_or (a := (0 : ℂ)) (b := 1) (.inr one_ne_zero) t] with x hx hx1 hx0
  simp only [zero_add, one_mul] at hx0
  have h2 : (q * x) ^ 2 - 1 ≠ 0 := by simpa only [sub_eq_add_neg, add_comm, mul_pow] using hx1
  refine ⟨?_, div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm)
    (pow_ne_zero _ hq)) hx0) h2) (pow_ne_zero _ hx)⟩
  have dy := (hasDerivAt_id' x).const_mul q
  have d2 := dy.fun_pow 2
  have dn := d2.const_mul 4
  have dd := (d2.const_add 1).fun_pow 2
  refine (((dn.div dd (pow_ne_zero _ hx)).const_mul m).const_sub 1).congr_deriv ?_
  norm_num
  field_simp [hx]
  ring

end OSR.Toolkit
