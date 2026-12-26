module

public import OSR.Heads.EllipticE
import OSR.SymDeriv
import OSR.Toolkit.Elliptic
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

end OSR.Toolkit
