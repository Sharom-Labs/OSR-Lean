module

public import OSR.FractionalPower.Semantics
public import OSR.Toolkit.Provenance
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section

/-! # Section 2.3: exponentials with a real or complex base: where the exponent varies, and the laws of their powers -/

namespace OSR.Rubi.Section02_03

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_hasDerivAt_exponential_of_pos (F : ℝ) (h : FieldInterpretation.real.lt 0 F) : FieldInterpretation.real.lnDefined F ∧
    ∀ p, PowerExtension.real.powDefined F p ∧ HasDerivAt (fun q => PowerExtension.real.pow F q)
      (PowerExtension.real.pow F p * FieldInterpretation.real.ln F) p :=
  have h' : 0 < F := h
  ⟨h', fun p => ⟨Or.inl h', (Real.hasStrictDerivAt_const_rpow h' p).hasDerivAt⟩⟩

theorem complex_hasDerivAt_exponential_of_pos (F : ℂ) (h : FieldInterpretation.complex.lt 0 F) :
    FieldInterpretation.complex.lnDefined F ∧
    ∀ p, PowerExtension.complex.powDefined F p ∧ HasDerivAt (fun q => PowerExtension.complex.pow F q)
      (PowerExtension.complex.pow F p * FieldInterpretation.complex.ln F) p := by
  obtain ⟨-, -, h⟩ := h
  have hs : F ∈ Complex.slitPlane := Or.inl (by simpa using h)
  have h0 := Complex.slitPlane_ne_zero hs
  exact ⟨h0, fun p => ⟨Or.inl hs, (Complex.hasStrictDerivAt_const_cpow (Or.inl h0)).hasDerivAt⟩⟩

/-- If `F^(q v)` is defined near `t`, either `F^p` is defined for every `p`, or `q` takes
integer values near `t` and is constant there. -/
theorem real_powDefined_forall_or_exponent_eventually_constant (F : ℝ) (q : ℝ → ℝ) (t : ℝ) (hq : ContinuousAt q t)
    (h : ∀ᶠ v in 𝓝 t, PowerExtension.real.powDefined F (q v)) :
    (FieldInterpretation.real.lnDefined F ∧ ∀ p, PowerExtension.real.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t := by
  by_cases hF : 0 < F
  · exact Or.inl ⟨hF, fun p => Or.inl hF⟩
  have hi : ∀ᶠ v in 𝓝 t, ∃ k : ℤ, q v = k := h.mono fun v hv => (hv.resolve_left hF).2
  obtain ⟨k₀, h0⟩ := hi.self_of_nhds
  refine Or.inr ?_
  filter_upwards [hi, hq.eventually (Metric.ball_mem_nhds (q t) one_pos)] with v ⟨k, hk⟩ hb
  change dist (q v) (q t) < 1 at hb
  rw [hk, h0, Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hb
  have hb' : |k - k₀| < 1 := by exact_mod_cast hb
  rw [hk, h0, sub_eq_zero.1 (Int.abs_lt_one_iff.1 hb')]

theorem complex_powDefined_forall_or_exponent_eventually_constant (F : ℂ) (q : ℂ → ℂ) (t : ℂ) (hq : ContinuousAt q t)
    (h : ∀ᶠ v in 𝓝 t, PowerExtension.complex.powDefined F (q v)) :
    (FieldInterpretation.complex.lnDefined F ∧ ∀ p, PowerExtension.complex.powDefined F p) ∨
      ∀ᶠ v in 𝓝 t, q v = q t := by
  by_cases hF : F ∈ Complex.slitPlane
  · exact Or.inl ⟨Complex.slitPlane_ne_zero hF, fun p => Or.inl hF⟩
  have hi : ∀ᶠ v in 𝓝 t, ∃ k : ℤ, q v = k := h.mono fun v hv => (hv.resolve_left hF).2
  obtain ⟨k₀, h0⟩ := hi.self_of_nhds
  refine Or.inr ?_
  filter_upwards [hi, hq.eventually (Metric.ball_mem_nhds (q t) one_pos)] with v ⟨k, hk⟩ hb
  change dist (q v) (q t) < 1 at hb
  rw [hk, h0, Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast,
    ← Int.cast_abs] at hb
  have hb' : |k - k₀| < 1 := by exact_mod_cast hb
  rw [hk, h0, sub_eq_zero.1 (Int.abs_lt_one_iff.1 hb')]

theorem real_exponential_base_laws (F : ℝ) : (FieldInterpretation.real.lnDefined F →
    F ≠ 0 ∧ (∀ p, PowerExtension.real.pow F p ≠ 0) ∧
    (∀ (s : ℝ) (k : ℤ), PowerExtension.real.pow F (s * k) = PowerExtension.real.pow F s ^ k) ∧
    ∀ G, FieldInterpretation.real.lnDefined G → ∀ p q r, q * FieldInterpretation.real.ln G = r * FieldInterpretation.real.ln F →
      PowerExtension.real.pow G (p + q) = PowerExtension.real.pow G p * PowerExtension.real.pow F r) ∧
    ∀ p, PowerExtension.real.powDefined F p → PowerExtension.real.powDefined F (-p) := by
  refine ⟨fun h => ?_, fun p h => h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, -k, by rw [hk]; push_cast; rfl⟩⟩
  have h' : 0 < F := h
  refine ⟨h'.ne', fun p => (Real.rpow_pos_of_pos h' p).ne', fun s k => ?_, fun G hG p q r e => ?_⟩
  · change F ^ (s * k) = (F ^ s) ^ k
    rw [Real.rpow_mul h'.le, Real.rpow_intCast]
  · have hG' : 0 < G := hG
    have e' : q * Real.log G = r * Real.log F := e
    change G ^ (p + q) = G ^ p * F ^ r
    rw [Real.rpow_def_of_pos hG', Real.rpow_def_of_pos hG', Real.rpow_def_of_pos h',
      ← Real.exp_add]
    congr 1
    linear_combination e'

theorem complex_exponential_base_laws (F : ℂ) : (FieldInterpretation.complex.lnDefined F →
    F ≠ 0 ∧ (∀ p, PowerExtension.complex.pow F p ≠ 0) ∧
    (∀ (s : ℂ) (k : ℤ), PowerExtension.complex.pow F (s * k) = PowerExtension.complex.pow F s ^ k) ∧
    ∀ G, FieldInterpretation.complex.lnDefined G → ∀ p q r,
      q * FieldInterpretation.complex.ln G = r * FieldInterpretation.complex.ln F →
        PowerExtension.complex.pow G (p + q) = PowerExtension.complex.pow G p * PowerExtension.complex.pow F r) ∧
    ∀ p, PowerExtension.complex.powDefined F p → PowerExtension.complex.powDefined F (-p) := by
  refine ⟨fun h => ?_, fun p h => h.imp id fun ⟨h0, k, hk⟩ => ⟨h0, -k, by rw [hk]; push_cast; rfl⟩⟩
  have h' : F ≠ 0 := h
  refine ⟨h', fun p => ?_, fun s k => ?_, fun G hG p q r e => ?_⟩
  · change F ^ p ≠ 0
    rw [Complex.cpow_def_of_ne_zero h']
    exact Complex.exp_ne_zero _
  · change F ^ (s * k) = (F ^ s) ^ k
    rw [Complex.cpow_def_of_ne_zero h', Complex.cpow_def_of_ne_zero h', ← Complex.exp_int_mul]
    congr 1
    ring
  · have hG' : G ≠ 0 := hG
    have e' : q * Complex.log G = r * Complex.log F := e
    change G ^ (p + q) = G ^ p * F ^ r
    rw [Complex.cpow_def_of_ne_zero hG', Complex.cpow_def_of_ne_zero hG',
      Complex.cpow_def_of_ne_zero h', ← Complex.exp_add]
    congr 1
    linear_combination e'

end

end OSR.Rubi.Section02_03
