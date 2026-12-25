module

public import OSR.Heads.CosIntegral
public import OSR.Heads.SinIntegral
public import OSR.Toolkit.IntegralFunctions

@[expose] public section
noncomputable section

/-! # Section 8.4: the sine and cosine integrals, for both domains -/

namespace OSR.Rubi.Section08_04

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem sinIntegral_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.sinIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.sinIntegral]

/-- `SinIntegral` over ℝ. -/
theorem sinIntegral_derivativeLaws_real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.sinIntegral]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) ⟨"rubi1", "SinIntegral"⟩ Heads.realSinIntegral
      FieldInterpretation.real.sin Set.univ := by
  have h := hE Heads.sinIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.sinIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => iff_of_true ((h [z]).2.2 trivial) trivial,
    fun z _ => exists_hasDerivAt_mul_eq_of_dslope Real.sin_zero (Heads.hasDerivAt_realSinIntegral z)⟩

theorem sinIntegral_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.sinIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.sinIntegral]

/-- `SinIntegral` over ℂ. -/
theorem sinIntegral_derivativeLaws_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.sinIntegral]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) ⟨"rubi1", "SinIntegral"⟩ Heads.complexSinIntegral
      FieldInterpretation.complex.sin Set.univ := by
  have h := hE Heads.sinIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.sinIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => iff_of_true ((h [z]).2.2 trivial) trivial,
    fun z _ => exists_hasDerivAt_mul_eq_of_dslope Complex.sin_zero (Heads.hasDerivAt_complexSinIntegral z)⟩

theorem cosIntegral_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.cosIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.cosIntegral]

/-- `CosIntegral` over ℝ. -/
theorem cosIntegral_derivativeLaws_real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.cosIntegral]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) ⟨"rubi1", "CosIntegral"⟩ Heads.realCosIntegral
      FieldInterpretation.real.cos (Set.Ioi 0) := by
  have h := hE Heads.cosIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.cosIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => exists_hasDerivAt_mul_eq_of_div (ne_of_gt hz) (Heads.hasDerivAt_realCosIntegral hz)⟩

theorem cosIntegral_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.cosIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.cosIntegral]

/-- `CosIntegral` over ℂ. -/
theorem cosIntegral_derivativeLaws_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.cosIntegral]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) ⟨"rubi1", "CosIntegral"⟩ Heads.complexCosIntegral
      FieldInterpretation.complex.cos Complex.slitPlane := by
  have h := hE Heads.cosIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.cosIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => exists_hasDerivAt_mul_eq_of_div (Complex.slitPlane_ne_zero hz) (Heads.hasDerivAt_complexCosIntegral hz)⟩

end

end OSR.Rubi.Section08_04
