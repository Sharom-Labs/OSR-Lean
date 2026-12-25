module

public import OSR.Heads.IncompleteGamma
import OSR.Toolkit.PowersOfSquares

@[expose] public section
noncomputable section

/-! # Section 8.6: the incomplete gamma function: `IncompleteGammaDerivativeLaws`, for both domains -/

namespace OSR.Rubi.Section08_06

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `I` reads `Gamma[a, z]` as `Γ a z`, defined for `z` in `D a`.  In `step`, `g'` is the
derivative `-z^(a-1) e⁻ᶻ`, so `g' z` is the last term of `Γ(a+1, z) = a Γ(a, z) + z^a e⁻ᶻ`. -/
structure IncompleteGammaDerivativeLaws (I : FieldInterpretation 𝕜) (Γ : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) : Prop where
  head : ∀ a z, I.ext.head ⟨"rubi1", "Gamma"⟩ [a, z] = Γ a z
  dom : ∀ a z, I.ext.headDefined ⟨"rubi1", "Gamma"⟩ [a, z] ↔ z ∈ D a
  add_one : ∀ a, ∀ z ∈ D a, z ∈ D (a + 1)
  /-- `Γ(a-1, z)` is defined for every `z` if `a > 1` is an integer. -/
  sub_one : ∀ a, (∃ k, I.toInt? a = some k) → I.lt 1 a → ∀ z, z ∈ D (a + -1)
  step : ∀ a, ∀ z ∈ D a, ∃ g', HasDerivAt (Γ a) g' z ∧ Γ (a + 1) z = a * Γ a z - g' * z

theorem incompleteGamma_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.incompleteGamma] := by
  simp [AllHeadsHaveMeaning, Heads.incompleteGamma]

theorem incompleteGamma_allHeadsHaveMeaning_complex :
    AllHeadsHaveMeaning HeadSemantics.complex [Heads.incompleteGamma] := by
  simp [AllHeadsHaveMeaning, Heads.incompleteGamma]

theorem IncompleteGammaDerivativeLaws.real {E : HeadInterpretation ℝ}
    (hE : E.Admits HeadSemantics.real [Heads.incompleteGamma]) :
    IncompleteGammaDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) realIncompleteGamma realIncompleteGammaDomain := by
  have h := hE Heads.incompleteGamma (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma] at h
  refine ⟨fun a z => (h [a, z]).1, fun a z => (h [a, z]).2,
    fun a z hz => realIncompleteGammaDomain_add_one hz, fun a hk ha z => ?_,
    fun a z hz => ⟨_, hasDerivAt_realIncompleteGamma hz, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hk
    have hk' : a = k := (intValue?_eq_some_iff a k).1 hk
    have h0 : (1 : ℝ) < a := ha
    rw [hk'] at h0
    have h1 : 1 < k := by exact_mod_cast h0
    refine Or.inr ⟨(k - 2).toNat, ?_⟩
    have h2 : (((k - 2).toNat : ℤ) : ℝ) = ((k - 2 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h2
    rw [h2, ← hk']
    ring
  · have e : z ^ a = z ^ (a - 1) * z := by
      rcases hz with hz | ⟨n, rfl⟩
      · rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
      · rw [add_sub_cancel_right, Real.rpow_natCast, ← pow_succ]
        exact_mod_cast Real.rpow_natCast z (n + 1)
    rw [realIncompleteGamma_add_one hz, e]
    ring

theorem IncompleteGammaDerivativeLaws.complex {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [Heads.incompleteGamma]) :
    IncompleteGammaDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) complexIncompleteGamma incompleteGammaDomain := by
  have h := hE Heads.incompleteGamma (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma] at h
  refine ⟨fun a z => (h [a, z]).1, fun a z => (h [a, z]).2,
    fun a z hz => incompleteGammaDomain_add_one hz, fun a hk ha z => ?_,
    fun a z hz => ⟨_, hasDerivAt_complexIncompleteGamma hz, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hk
    have hk' : a = k := (intValue?_eq_some_iff a k).1 hk
    have h0 : (1 : ℂ).re < a.re := ha.2.2
    rw [hk', Complex.one_re, Complex.intCast_re] at h0
    have h1 : 1 < k := by exact_mod_cast h0
    refine Or.inr ⟨(k - 2).toNat, ?_⟩
    have h2 : (((k - 2).toNat : ℤ) : ℂ) = ((k - 2 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h2
    rw [h2, ← hk']
    ring
  · have e : z ^ a = z ^ (a - 1) * z := by
      rcases hz with hz | ⟨n, rfl⟩
      · conv_lhs => rw [← sub_add_cancel a 1, Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hz),
          Complex.cpow_one]
      · rw [add_sub_cancel_right, Complex.cpow_natCast, ← pow_succ]
        exact_mod_cast Complex.cpow_natCast z (n + 1)
    rw [complexIncompleteGamma_add_one hz, e]
    ring

end

end OSR.Rubi.Section08_06
