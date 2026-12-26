module

public import OSR.Heads.EllipticE
public import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticPiComplex

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Heads Filter Topology

/-- If the prefactor's square is constant, the two root factors cancel the
radicands in the derivative of the elliptic F expression. -/
theorem hasDerivAt_elliptic_f_with_root_factors (E : HeadInterpretation ℂ)
    {P w W : ℂ → ℂ} {m C W' t : ℂ} (hP : DifferentiableAt ℂ P t) (hP0 : P t ≠ 0)
    (hw : DifferentiableAt ℂ w t) (hw0 : w t ≠ 0)
    (hW : ∀ v, w v ^ 2 = W v) (hW' : HasDerivAt W W' t)
    (h : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m * W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m * W v)) = C) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticFDomain (ComplexFunctions.arcsin (w v)) m) ∧
      HasDerivAt (fun v => P v * (ComplexFunctions.sqrt (1 - W v) * ComplexFunctions.sqrt (1 - m * W v)) *
        complexEllipticF (ComplexFunctions.arcsin (w v)) m) (P t * (W' / (2 * w t))) t := by
  have rs₁ := h.mono fun v hv => (show SquareRootDefinedAndNonzero
      (FieldInterpretation.complex.withHeadInterpretation E) (1 - w v ^ 2) by
    rw [hW]; exact ⟨⟨intValue?_two_complex, .inl hv.1⟩, Complex.slitPlane_ne_zero hv.1⟩)
  have rs₂ := h.mono fun v hv => (show SquareRootDefinedAndNonzero
      (FieldInterpretation.complex.withHeadInterpretation E) (1 - m * w v ^ 2) by
    rw [hW]; exact ⟨⟨intValue?_two_complex, .inl hv.2.1⟩, Complex.slitPlane_ne_zero hv.2.1⟩)
  obtain ⟨_, hD, hd⟩ := (EllipticIntegralDerivativeLaws.complex E).hasDerivAt_ellipticF_of_arcsin rs₁ rs₂ hw.hasDerivAt
  have d₁ := complex_sqrt_differentiable (u := fun v => 1 - W v) h.self_of_nhds.1
    (hW'.differentiableAt.const_sub 1)
  have d₂ := complex_sqrt_differentiable (u := fun v => 1 - m * W v) h.self_of_nhds.2.1
    ((hW'.differentiableAt.const_mul m).const_sub 1)
  have r₁ := complex_sqrt_ne_zero h.self_of_nhds.1
  have r₂ := complex_sqrt_ne_zero h.self_of_nhds.2.1
  refine ⟨hD, (hasDerivAt_mul_of_sq_eventually_const (hP.fun_mul (d₁.fun_mul d₂))
    (h.mono fun v hv => by simpa [mul_pow, ComplexFunctions.sqrt] using hv.2.2)
    (mul_ne_zero hP0 (mul_ne_zero r₁ r₂)) hd).congr_deriv ?_⟩
  have he : 2 * w t * deriv w t = W' := by
    have hdW := (hw.hasDerivAt.fun_pow 2).congr_of_eventuallyEq (.of_forall fun v => (hW v).symm)
    simpa using hdW.unique hW'
  change P t * (ComplexFunctions.sqrt (1 - W t) * ComplexFunctions.sqrt (1 - m * W t)) *
    ((ComplexFunctions.sqrt (1 - m * w t ^ 2))⁻¹ * ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * deriv w t)) = _
  rw [hW, ← he]
  field_simp [r₁, r₂]
  rw [mul_comm (W t) m, mul_div_cancel_left₀ _ r₂]

/-- A locally constant root prefactor times `E(arcsin w | m)`, differentiated
without discarding the principal-root branch. -/
theorem hasDerivAt_elliptic_e_with_root_factors (E : HeadInterpretation ℂ)
    {P w W : ℂ → ℂ} {m C W' t : ℂ} (hP : DifferentiableAt ℂ P t) (hP0 : P t ≠ 0)
    (hw : DifferentiableAt ℂ w t) (hw0 : w t ≠ 0)
    (hW : ∀ v, w v ^ 2 = W v) (hW' : HasDerivAt W W' t)
    (h : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m * W v ∈ Complex.slitPlane ∧
      P v ^ 2 * ((1 - W v) * (1 - m * W v)) = C) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticEDomain (ComplexFunctions.arcsin (w v)) m) ∧
      HasDerivAt (fun v => P v * (ComplexFunctions.sqrt (1 - W v) * ComplexFunctions.sqrt (1 - m * W v)) *
        complexEllipticE (ComplexFunctions.arcsin (w v)) m) (P t * (W' / (2 * w t)) * (1 - m * W t)) t := by
  have rs₁ := h.mono fun v hv => (show SquareRootDefinedAndNonzero
      (FieldInterpretation.complex.withHeadInterpretation E) (1 - w v ^ 2) by
    rw [hW]; exact ⟨⟨intValue?_two_complex, .inl hv.1⟩, Complex.slitPlane_ne_zero hv.1⟩)
  have rs₂ := h.mono fun v hv => (show SquareRootDefinedAndNonzero
      (FieldInterpretation.complex.withHeadInterpretation E) (1 - m * w v ^ 2) by
    rw [hW]; exact ⟨⟨intValue?_two_complex, .inl hv.2.1⟩, Complex.slitPlane_ne_zero hv.2.1⟩)
  obtain ⟨_, hD, hd⟩ := (EllipticIntegralDerivativeLaws.complex E).hasDerivAt_ellipticE_of_arcsin rs₁ rs₂ hw.hasDerivAt
  have d₁ := complex_sqrt_differentiable (u := fun v => 1 - W v) h.self_of_nhds.1
    (hW'.differentiableAt.const_sub 1)
  have d₂ := complex_sqrt_differentiable (u := fun v => 1 - m * W v) h.self_of_nhds.2.1
    ((hW'.differentiableAt.const_mul m).const_sub 1)
  have r₁ := complex_sqrt_ne_zero h.self_of_nhds.1
  have r₂ := complex_sqrt_ne_zero h.self_of_nhds.2.1
  refine ⟨hD, (hasDerivAt_mul_of_sq_eventually_const (hP.fun_mul (d₁.fun_mul d₂))
    (h.mono fun v hv => by simpa [mul_pow, ComplexFunctions.sqrt] using hv.2.2)
    (mul_ne_zero hP0 (mul_ne_zero r₁ r₂)) hd).congr_deriv ?_⟩
  have he : 2 * w t * deriv w t = W' := by
    have hdW := (hw.hasDerivAt.fun_pow 2).congr_of_eventuallyEq (.of_forall fun v => (hW v).symm)
    simpa using hdW.unique hW'
  change P t * (ComplexFunctions.sqrt (1 - W t) * ComplexFunctions.sqrt (1 - m * W t)) *
    ((ComplexFunctions.sqrt (1 - m * w t ^ 2)) * ((ComplexFunctions.sqrt (1 - w t ^ 2))⁻¹ * deriv w t)) = _
  rw [hW, ← he]
  rw [← show ComplexFunctions.sqrt (1 - m * W t) ^ 2 = 1 - m * W t by simp [ComplexFunctions.sqrt]]
  field_simp [r₁]
  simp [ComplexFunctions.sqrt]

end OSR.Toolkit
