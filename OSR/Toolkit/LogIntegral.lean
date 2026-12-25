module

public import OSR.Heads.LogIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! # Lemmas for the rules with `LogIntegral`

`LogarithmIntegralDerivativeLaws` collects what the proofs use, so that one proof serves ℝ and ℂ. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `I` reads the head `LogIntegral` as `G`, defined on `D`, with the derivative `1 / log z`. -/
structure LogarithmIntegralDerivativeLaws (I : FieldInterpretation 𝕜) (G : 𝕜 → 𝕜) (D : Set 𝕜) : Prop where
  head : ∀ z, I.ext.head ⟨"rubi1", "LogIntegral"⟩ [z] = G z
  dom : ∀ z, I.ext.headDefined ⟨"rubi1", "LogIntegral"⟩ [z] ↔ z ∈ D
  ln : ∀ z ∈ D, I.lnDefined z ∧ I.ln z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z ∧ z ≠ 0
  deriv : ∀ z ∈ D, HasDerivAt G (I.ln z)⁻¹ z

theorem logIntegral_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.logIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.logIntegral]

theorem logIntegral_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.logIntegral] := by
  simp [AllHeadsHaveMeaning, Heads.logIntegral]

theorem LogarithmIntegralDerivativeLaws.real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.logIntegral]) :
    LogarithmIntegralDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) Heads.realLogIntegral {x | 0 < x ∧ x ≠ 1} := by
  have h := hE Heads.logIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.logIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => ⟨hz.1, Real.log_ne_zero_of_pos_of_ne_one hz.1 hz.2, Real.hasDerivAt_log hz.1.ne',
      hz.1.ne'⟩,
    fun z hz => Heads.hasDerivAt_realLogIntegral hz.1 hz.2⟩

theorem LogarithmIntegralDerivativeLaws.complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.logIntegral]) :
    LogarithmIntegralDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexLogIntegral
      {z | z ∈ Complex.slitPlane ∧ Complex.log z ∈ Complex.slitPlane} := by
  have h := hE Heads.logIntegral (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.logIntegral] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => ⟨Complex.slitPlane_ne_zero hz.1, Complex.slitPlane_ne_zero hz.2,
      Complex.hasDerivAt_log hz.1, Complex.slitPlane_ne_zero hz.1⟩,
    fun z hz => Heads.hasDerivAt_complexLogIntegral hz.1 hz.2⟩

end OSR.Toolkit
