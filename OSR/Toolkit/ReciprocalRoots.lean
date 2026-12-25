module

public import OSR.Toolkit.EllipticArc
import OSR.Toolkit.SlitRoots
import OSR.Toolkit.SqrtRatio

@[expose] public section

/-! # Square roots in the derivatives of inverse functions of `1/w`

`√(s - 1) = √s √(1 - 1/s)` where `s` and `1 - 1/s` are off the branch cut: with `s = w²` this is
the factor of the integrals of `arcsin (1/w)` and `arccos (1/w)`, and with `s = -w²` the one of
`arcsinh (1/w)`.  The one of `arccosh (1/w)` has the two roots `√(1 - w)` and `√(1 + w)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

structure ReciprocalRoots (I : FieldInterpretation 𝕜) : Prop where
  add_one : ∀ s, SquareRootDefinedAndNonzero I s → SquareRootDefinedAndNonzero I (1 + s)
  inv : ∀ s, SquareRootDefinedAndNonzero I s → SquareRootDefinedAndNonzero I s⁻¹ ∧ I.root s⁻¹ 2 = (I.root s 2)⁻¹
  sub_one : ∀ s, SquareRootDefinedAndNonzero I s → SquareRootDefinedAndNonzero I (1 + -s⁻¹) → SquareRootDefinedAndNonzero I (s + -1)
  ratio : ∀ s, SquareRootDefinedAndNonzero I s → SquareRootDefinedAndNonzero I (s + -1) →
    SquareRootDefinedAndNonzero I (1 + -s⁻¹) ∧ I.root (1 + -s⁻¹) 2 = I.root (s + -1) 2 * (I.root s 2)⁻¹
  ne : ∀ s, SquareRootDefinedAndNonzero I s → I.root s 2 ≠ 0
  sq : ∀ s, SquareRootDefinedAndNonzero I s → I.root s 2 ^ 2 = s

theorem squareRootDefinedAndNonzero_real_iff_pos {E : HeadInterpretation ℝ} {u : ℝ} : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) u ↔ 0 < u :=
  ⟨fun h => lt_of_le_of_ne h.1.2 (Ne.symm h.2), fun h => ⟨⟨intValue?_two_real, h.le⟩, h.ne'⟩⟩

theorem ReciprocalRoots.real (E : HeadInterpretation ℝ) : ReciprocalRoots (FieldInterpretation.real.withHeadInterpretation E) where
  add_one s h := by rw [squareRootDefinedAndNonzero_real_iff_pos] at h ⊢; linarith
  inv s h := by rw [squareRootDefinedAndNonzero_real_iff_pos] at h ⊢; exact ⟨inv_pos.2 h, Real.sqrt_inv s⟩
  sub_one s h h1 := by
    rw [squareRootDefinedAndNonzero_real_iff_pos] at h h1 ⊢
    have := mul_pos h h1
    rwa [mul_add, mul_one, mul_neg, mul_inv_cancel₀ h.ne'] at this
  ratio s h h1 := by
    have h2 := SqrtOneSubDivLaw.real E s 1 (show (0 : ℝ) < 1 from one_pos) h
      (by rwa [← sub_eq_add_neg] at h1)
    simpa only [one_mul, sub_eq_add_neg] using h2
  ne s h := (Real.sqrt_pos.2 (squareRootDefinedAndNonzero_real_iff_pos.1 h)).ne'
  sq s h := Real.sq_sqrt (squareRootDefinedAndNonzero_real_iff_pos.1 h).le

theorem ReciprocalRoots.complex (E : HeadInterpretation ℂ) : ReciprocalRoots (FieldInterpretation.complex.withHeadInterpretation E) where
  add_one s h := by
    rw [add_comm]
    exact (BranchCutPointLaws.complex E).add s 1 ⟨rfl, by simp, by simp⟩ h
  inv := (BranchCutPointLaws.complex E).inv
  sub_one s h h1 := by
    rw [squareRootDefinedAndNonzero_complex_iff_mem_slitPlane] at h h1 ⊢
    by_cases hi : s.im = 0
    · lift s to ℝ using hi
      have h2 : (1 + -(s : ℂ)⁻¹) = ((1 + -s⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      have h3 : ((s : ℂ) + -1) = ((s + -1 : ℝ) : ℂ) := by push_cast; rfl
      rw [h2, Complex.ofReal_mem_slitPlane] at h1
      rw [Complex.ofReal_mem_slitPlane] at h
      rw [h3, Complex.ofReal_mem_slitPlane]
      have := mul_pos h h1
      rwa [mul_add, mul_one, mul_neg, mul_inv_cancel₀ h.ne'] at this
    · exact .inr (by simpa using hi)
  ratio s h h1 := by
    have h2 := SqrtOneSubDivLaw.complex E s 1 ⟨rfl, by simp, by simp⟩ h
      (by rwa [← sub_eq_add_neg] at h1)
    simpa only [one_mul, sub_eq_add_neg] using h2
  ne s h h0 := by
    have := complex_sqrt_re (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.1 h)
    rw [show ComplexFunctions.sqrt s = 0 from h0] at this
    simp at this
  sq s _ := complex_sqrt_sq s

namespace ReciprocalRoots

variable {I : FieldInterpretation 𝕜}

theorem root_sub_one_eq_root_mul_root_one_sub_inv (R : ReciprocalRoots I) {s : 𝕜} (h : SquareRootDefinedAndNonzero I s) (h1 : SquareRootDefinedAndNonzero I (1 + -s⁻¹)) :
    SquareRootDefinedAndNonzero I (s + -1) ∧ I.root (s + -1) 2 = I.root s 2 * I.root (1 + -s⁻¹) 2 := by
  have h2 := R.sub_one s h h1
  refine ⟨h2, ?_⟩
  rw [(R.ratio s h h2).2, mul_comm, inv_mul_cancel_right₀ (R.ne s h)]

/-- The radicands of the derivative of `arccosh_reciprocal_radicands (1/w)` and those of the integral by parts. -/
theorem arccosh_reciprocal_radicands (R : ReciprocalRoots I) {w : 𝕜} (h0 : w ≠ 0) (h1 : SquareRootDefinedAndNonzero I (-1 + w⁻¹))
    (h2 : SquareRootDefinedAndNonzero I (1 + w⁻¹)) :
    SquareRootDefinedAndNonzero I (1 + -w) ∧ SquareRootDefinedAndNonzero I (1 + w) ∧
      (SquareRootDefinedAndNonzero I (1 + w)⁻¹ ∧ I.root (1 + w)⁻¹ 2 = (I.root (1 + w) 2)⁻¹) ∧
      I.root (1 + -w) 2 * I.root (1 + w) 2 = w * (I.root (-1 + w⁻¹) 2 * I.root (1 + w⁻¹) 2) := by
  have hu : SquareRootDefinedAndNonzero I w⁻¹ := by simpa using R.add_one _ h1
  have hw := R.inv _ hu
  rw [inv_inv] at hw
  have h3 := R.ratio w⁻¹ hu (by rwa [add_comm])
  rw [inv_inv, add_comm w⁻¹] at h3
  have hs : 1 + -(1 + w⁻¹)⁻¹ = (1 + w)⁻¹ := by
    have := h2.2
    have h5 : 1 + w ≠ 0 := fun h => this (by field_simp; linear_combination h)
    have h6 : w + 1 ≠ 0 := by rwa [add_comm]
    field_simp
    ring
  have h4 := R.ratio (1 + w⁻¹) h2 (by simpa using hu)
  rw [hs, show 1 + w⁻¹ + -1 = w⁻¹ by ring] at h4
  have h5 := R.inv _ h4.1
  rw [inv_inv] at h5
  refine ⟨h3.1, h5.1, ⟨h4.1, by rw [h5.2, inv_inv]⟩, ?_⟩
  rw [h3.2, h5.2, h4.2]
  have r0 := R.ne _ hu
  have r1 := R.sq _ hu
  have r2 : w = (I.root w⁻¹ 2 ^ 2)⁻¹ := by rw [r1, inv_inv]
  generalize I.root w⁻¹ 2 = r at *
  generalize I.root (-1 + w⁻¹) 2 = p, I.root (1 + w⁻¹) 2 = q at *
  rw [r2]
  field_simp

end ReciprocalRoots

end OSR.Toolkit
