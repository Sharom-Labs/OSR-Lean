module

public import OSR.Heads.ExpIntegralE
public import OSR.Heads.ExpIntegralEi
public import OSR.Toolkit.IntegralFunctions

@[expose] public section
noncomputable section

/-! # Section 8.3: the exponential integrals `Ei` and `E_n`: `ExponentialIntegralEDerivativeLaws`, for both domains -/

namespace OSR.Rubi.Section08_03

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

theorem expIntegralEi_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.expIntegralEi] := by
  simp [AllHeadsHaveMeaning, Heads.expIntegralEi]

/-- `ExpIntegralEi` over ℝ. -/
theorem expIntegralEi_integralFunctionDerivativeLaws_real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.expIntegralEi]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) ⟨"rubi1", "ExpIntegralEi"⟩ Heads.realExpIntegralEi
      FieldInterpretation.real.exp {x | x ≠ 0} := by
  have h := hE Heads.expIntegralEi (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralEi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => exists_hasDerivAt_mul_eq_of_div hz (Heads.hasDerivAt_realExpIntegralEi hz)⟩

theorem expIntegralEi_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.expIntegralEi] := by
  simp [AllHeadsHaveMeaning, Heads.expIntegralEi]

/-- `ExpIntegralEi` over ℂ. -/
theorem expIntegralEi_integralFunctionDerivativeLaws_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex [Heads.expIntegralEi]) :
    IntegralFunctionDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) ⟨"rubi1", "ExpIntegralEi"⟩ Heads.complexExpIntegralEi
      FieldInterpretation.complex.exp Complex.slitPlane := by
  have h := hE Heads.expIntegralEi (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralEi] at h
  exact ⟨fun z => (h [z]).1, fun z => (h [z]).2,
    fun z hz => exists_hasDerivAt_mul_eq_of_div (Complex.slitPlane_ne_zero hz) (Heads.hasDerivAt_complexExpIntegralEi hz)⟩

/-- `I` reads `ExpIntegralE[n, z]` as `E n z`, defined for `z` in `D n`. -/
structure ExponentialIntegralEDerivativeLaws (I : FieldInterpretation 𝕜) (E : 𝕜 → 𝕜 → 𝕜) (D : 𝕜 → Set 𝕜) : Prop where
  head : ∀ n z, I.ext.head ⟨"rubi1", "ExpIntegralE"⟩ [n, z] = E n z
  dom : ∀ n z, I.ext.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ D n
  ne_zero : ∀ n, ∀ z ∈ D n, z ≠ 0
  sub_one : ∀ n, ∀ z ∈ D n, z ∈ D (n + -1)
  /-- `E_(n+1)` is defined where `E_n` is, if `n` is a negative integer. -/
  add_one : ∀ m n, m + n = 0 → (∃ k, I.toInt? m = some k) → I.lt 0 m → ∀ z ∈ D n, z ∈ D (n + 1)
  deriv : ∀ n, ∀ z ∈ D n, HasDerivAt (E n) (-E (n + -1) z) z

theorem expIntegralE_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real [Heads.expIntegralE] := by
  simp [AllHeadsHaveMeaning, Heads.expIntegralE]

theorem expIntegralE_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex [Heads.expIntegralE] := by
  simp [AllHeadsHaveMeaning, Heads.expIntegralE]

theorem ExponentialIntegralEDerivativeLaws.real {E : HeadInterpretation ℝ} (hE : E.Admits HeadSemantics.real [Heads.expIntegralE]) :
    ExponentialIntegralEDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) Heads.realExpIntegralE
      Heads.realExpIntegralEDomain := by
  have h := hE Heads.expIntegralE (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE] at h
  refine ⟨fun n z => (h [n, z]).1, fun n z => (h [n, z]).2,
    fun n z hz => Heads.realExpIntegralEDomain_ne_zero hz, fun n z hz => ?_, fun m n hmn hk hm z hz => ?_,
    fun n z hz => ?_⟩
  · simpa [sub_eq_add_neg] using Heads.realExpIntegralEDomain_sub_one hz
  · obtain ⟨k, hk⟩ := hk
    have hk' : m = k := (intValue?_eq_some_iff m k).1 hk
    have h0 : (0 : ℝ) < m := hm
    rw [hk'] at h0
    have h1 : 0 < k := by exact_mod_cast h0
    refine Or.inr ⟨Heads.realExpIntegralEDomain_ne_zero hz, (k - 1).toNat, ?_⟩
    have h2 : (((k - 1).toNat : ℤ) : ℝ) = ((k - 1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h2
    rw [h2, ← hk']
    linarith
  · simpa [sub_eq_add_neg] using Heads.hasDerivAt_realExpIntegralE hz

theorem ExponentialIntegralEDerivativeLaws.complex {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [Heads.expIntegralE]) :
    ExponentialIntegralEDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexExpIntegralE
      Heads.expIntegralEDomain := by
  have h := hE Heads.expIntegralE (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE] at h
  refine ⟨fun n z => (h [n, z]).1, fun n z => (h [n, z]).2,
    fun n z hz => Heads.expIntegralEDomain_ne_zero hz, fun n z hz => ?_, fun m n hmn hk hm z hz => ?_,
    fun n z hz => ?_⟩
  · simpa [sub_eq_add_neg] using Heads.expIntegralEDomain_sub_one hz
  · obtain ⟨k, hk⟩ := hk
    have hk' : m = k := (intValue?_eq_some_iff m k).1 hk
    have h0 : (0 : ℂ).re < m.re := hm.2.2
    rw [hk', Complex.zero_re, Complex.intCast_re] at h0
    have h1 : 0 < k := by exact_mod_cast h0
    refine Or.inr ⟨Heads.expIntegralEDomain_ne_zero hz, (k - 1).toNat, ?_⟩
    have h2 : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at h2
    rw [h2, ← hk']
    linear_combination hmn
  · simpa [sub_eq_add_neg] using Heads.hasDerivAt_complexExpIntegralE hz

end

end OSR.Rubi.Section08_03
