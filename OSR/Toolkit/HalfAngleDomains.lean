module

public import OSR.HeadSemantics
import OSR.Toolkit.HalfPowerLaws
import OSR.Toolkit.UniqueSquareRoots -- shake: keep (Lean needs it here; no declaration says why)

@[expose] public section

/-! # Where the half angles lie. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-! ### Arguments of `CosIntegral` and `CoshIntegral` -/

theorem half_add_half_arccosh_mem_Ioi (E : HeadInterpretation ℝ) (A y : ℝ) (hA : 0 < A ∨ A = 0)
    (hy : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arccosh y) (h0 : -1 + y ≠ 0) :
    A * 2⁻¹ + (FieldInterpretation.real.withHeadInterpretation E).fn .arccosh y * 2⁻¹ ∈ Set.Ioi 0 := by
  have h1 : 1 < y := lt_of_le_of_ne hy fun h => h0 (by linarith)
  have h2 : 0 < Real.arcosh y := Real.arcosh_pos h1
  have h3 : 0 ≤ A := hA.elim le_of_lt ge_of_eq
  change 0 < A * 2⁻¹ + Real.arcosh y * 2⁻¹
  positivity

/-- A number off the slit plane is a real number that is not positive. -/
theorem exists_ofReal_nonpos_of_notMem_slitPlane {z : ℂ} (h : z ∉ Complex.slitPlane) : ∃ r : ℝ, r ≤ 0 ∧ z = r := by
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  exact ⟨z.re, h.1, Complex.ext rfl (by simpa using h.2)⟩

theorem exists_nonneg_real_eq_of_complex_nonneg {E : HeadInterpretation ℂ} {A : ℂ} (hA : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 A ∨ A = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ A = r := by
  rcases hA with ⟨-, h1, h2⟩ | rfl
  · exact ⟨A.re, le_of_lt h2, Complex.ext rfl (by simpa using h1)⟩
  · exact ⟨0, le_rfl, by simp⟩

theorem half_add_half_arccosh_mem_slitPlane (E : HeadInterpretation ℂ) (A y : ℂ) (hA : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 A ∨ A = 0)
    (hy : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arccosh y) (_ : -1 + y ≠ 0) :
    A * 2⁻¹ + (FieldInterpretation.complex.withHeadInterpretation E).fn .arccosh y * 2⁻¹ ∈ Complex.slitPlane := by
  by_contra h
  obtain ⟨r, hr, h1⟩ := exists_ofReal_nonpos_of_notMem_slitPlane h
  obtain ⟨s, hs, rfl⟩ := exists_nonneg_real_eq_of_complex_nonneg hA
  have hy : y - 1 ∈ Complex.slitPlane := hy
  have h2 : ComplexFunctions.arccosh y * 2⁻¹ = ((r - s * 2⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [← h1]; exact (add_sub_cancel_left _ _).symm
  have h3 := complex_sqrt_re_pos hy
  rw [sub_eq_neg_add, (complex_sqrt_eq_half_arccosh hy).1, h2, complex_sqrt_two, ← Complex.ofReal_sinh,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h3
  have h4 := pos_of_mul_pos_right h3 (Real.sqrt_nonneg 2)
  rw [Real.sinh_pos_iff] at h4
  linarith

theorem half_add_half_arccos_mem_Ioi (E : HeadInterpretation ℝ) (A y : ℝ) (hA : 0 < A ∨ A = 0)
    (hy : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arccos y) (h0 : 1 - y ^ 2 ≠ 0) :
    A * 2⁻¹ + (FieldInterpretation.real.withHeadInterpretation E).fn .arccos y * 2⁻¹ ∈ Set.Ioi 0 := by
  have hy : -1 ≤ y ∧ y ≤ 1 := hy
  have h1 : y < 1 := lt_of_le_of_ne hy.2 fun h => h0 (by rw [h]; ring)
  have h2 : 0 < Real.arccos y := Real.arccos_pos.2 h1
  have h3 : 0 ≤ A := hA.elim le_of_lt ge_of_eq
  change 0 < A * 2⁻¹ + Real.arccos y * 2⁻¹
  positivity

theorem half_add_half_arccos_mem_slitPlane (E : HeadInterpretation ℂ) (A y : ℂ) (hA : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 A ∨ A = 0)
    (hy : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arccos y) (_ : 1 - y ^ 2 ≠ 0) :
    A * 2⁻¹ + (FieldInterpretation.complex.withHeadInterpretation E).fn .arccos y * 2⁻¹ ∈ Complex.slitPlane := by
  obtain ⟨s, hs, rfl⟩ := exists_nonneg_real_eq_of_complex_nonneg hA
  have h1 := complex_arcsin_re_mem_Ioo hy
  rw [Complex.mem_slitPlane_iff]
  left
  change 0 < ((s : ℂ) * 2⁻¹ + ((Real.pi : ℂ) / 2 - ComplexFunctions.arcsin y) * 2⁻¹).re
  rw [show (s : ℂ) * 2⁻¹ + ((Real.pi : ℂ) / 2 - ComplexFunctions.arcsin y) * 2⁻¹ =
    ((s / 2 + Real.pi / 4 : ℝ) : ℂ) - ((2⁻¹ : ℝ) : ℂ) * ComplexFunctions.arcsin y by push_cast; ring,
    Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  linarith [h1.2]

theorem half_add_sign_mul_half_arcsin_mem_Ioi (E : HeadInterpretation ℝ) (c A y : ℝ) (hc : c ^ 2 = 1)
    (hA : Real.pi * 2⁻¹ < A ∨ A = Real.pi * 2⁻¹)
    (hy : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arcsin y) (h0 : 1 - y ^ 2 ≠ 0) :
    A * 2⁻¹ + c * ((FieldInterpretation.real.withHeadInterpretation E).fn .arcsin y * 2⁻¹) ∈ Set.Ioi 0 := by
  have hy : -1 ≤ y ∧ y ≤ 1 := hy
  have h1 : y < 1 := lt_of_le_of_ne hy.2 fun h => h0 (by rw [h]; ring)
  have h2 : -1 < y := lt_of_le_of_ne hy.1 fun h => h0 (by rw [← h]; ring)
  have h3 := Real.neg_pi_div_two_lt_arcsin.2 h2
  have h4 := Real.arcsin_lt_pi_div_two.2 h1
  have h5 : Real.pi * 2⁻¹ ≤ A := hA.elim le_of_lt ge_of_eq
  change 0 < A * 2⁻¹ + c * (Real.arcsin y * 2⁻¹)
  rcases mul_self_eq_one_iff.1 ((pow_two c).symm.trans hc) with rfl | rfl <;> linarith

theorem half_add_sign_mul_half_arcsin_mem_slitPlane (E : HeadInterpretation ℂ) (c A y : ℂ) (hc : c ^ 2 = 1)
    (hA : (FieldInterpretation.complex.withHeadInterpretation E).lt ((FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹) A ∨
      A = (FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹)
    (hy : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arcsin y) (_ : 1 - y ^ 2 ≠ 0) :
    A * 2⁻¹ + c * ((FieldInterpretation.complex.withHeadInterpretation E).fn .arcsin y * 2⁻¹) ∈ Complex.slitPlane := by
  have hp : (FieldInterpretation.complex.withHeadInterpretation E).pi * 2⁻¹ = ((Real.pi / 2 : ℝ) : ℂ) := by
    push_cast; exact (div_eq_mul_inv _ _).symm
  rw [hp] at hA
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, Real.pi / 2 ≤ s ∧ A = s := by
    rcases hA with ⟨-, h1, h2⟩ | rfl
    · have h2 : ((Real.pi / 2 : ℝ) : ℂ).re < A.re := h2
      rw [Complex.ofReal_re] at h2
      exact ⟨A.re, h2.le, Complex.ext rfl (by simpa using h1)⟩
    · exact ⟨_, le_rfl, rfl⟩
  have h1 := complex_arcsin_re_mem_Ioo hy
  rw [Complex.mem_slitPlane_iff]
  left
  change 0 < ((s : ℂ) * 2⁻¹ + c * (ComplexFunctions.arcsin y * 2⁻¹)).re
  rcases mul_self_eq_one_iff.1 ((pow_two c).symm.trans hc) with rfl | rfl
  · rw [show (s : ℂ) * 2⁻¹ + 1 * (ComplexFunctions.arcsin y * 2⁻¹) =
      ((s / 2 : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) * ComplexFunctions.arcsin y by push_cast; ring,
      Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    linarith [h1.1]
  · rw [show (s : ℂ) * 2⁻¹ + -1 * (ComplexFunctions.arcsin y * 2⁻¹) =
      ((s / 2 : ℝ) : ℂ) - ((2⁻¹ : ℝ) : ℂ) * ComplexFunctions.arcsin y by push_cast; ring,
      Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    linarith [h1.2]

end OSR.Toolkit
