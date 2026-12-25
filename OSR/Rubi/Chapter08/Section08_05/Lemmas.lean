module

public import OSR.Heads.CoshIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Toolkit.IntegralFunctions

@[expose] public section
noncomputable section

/-! # Section 8.5: the hyperbolic sine and cosine integrals, for both domains -/

namespace OSR.Rubi.Section08_05

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem sinhIntegral_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.sinhIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.sinhIntegral]

/-- `SinhIntegral` over ℝ. -/
theorem sinhIntegral_derivativeLaws_real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.sinhIntegral]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) ⟨"rubi1", "SinhIntegral"⟩ Heads.realSinhIntegral
      (FieldInterpretation.real.fn .sinh) Set.univ := by
  have h := hE Heads.sinhIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.sinhIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => iff_of_true ((h [z]).2.2 trivial) trivial,
    fun z _ => exists_hasDerivAt_mul_eq_of_dslope Real.sinh_zero (Heads.hasDerivAt_realSinhIntegral z)⟩

theorem sinhIntegral_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.sinhIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.sinhIntegral]

/-- `SinhIntegral` over ℂ. -/
theorem sinhIntegral_derivativeLaws_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.sinhIntegral]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) ⟨"rubi1", "SinhIntegral"⟩ Heads.complexSinhIntegral
      (FieldInterpretation.complex.fn .sinh) Set.univ := by
  have h := hE Heads.sinhIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.sinhIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => iff_of_true ((h [z]).2.2 trivial) trivial,
    fun z _ => exists_hasDerivAt_mul_eq_of_dslope Complex.sinh_zero (Heads.hasDerivAt_complexSinhIntegral z)⟩

theorem coshIntegral_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.coshIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.coshIntegral]

/-- `CoshIntegral` over ℝ. -/
theorem coshIntegral_derivativeLaws_real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.coshIntegral]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) ⟨"rubi1", "CoshIntegral"⟩ Heads.realCoshIntegral
      (FieldInterpretation.real.fn .cosh) (Set.Ioi 0) := by
  have h := hE Heads.coshIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.coshIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => exists_hasDerivAt_mul_eq_of_div (ne_of_gt hz) (Heads.hasDerivAt_realCoshIntegral hz)⟩

theorem coshIntegral_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.coshIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.coshIntegral]

/-- `CoshIntegral` over ℂ. -/
theorem coshIntegral_derivativeLaws_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.coshIntegral]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) ⟨"rubi1", "CoshIntegral"⟩ Heads.complexCoshIntegral
      (FieldInterpretation.complex.fn .cosh) Complex.slitPlane := by
  have h := hE Heads.coshIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.coshIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => exists_hasDerivAt_mul_eq_of_div (Complex.slitPlane_ne_zero hz) (Heads.hasDerivAt_complexCoshIntegral hz)⟩

end

end OSR.Rubi.Section08_05
