module

public import OSR.Interp
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # A function with integer values nearby is constant there. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- An integer-valued function continuous at `t` is constant near `t`, in a field whose
nonzero integers have norm at least one. -/
theorem eventually_eq_of_eventually_int_of_norm (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) {g : 𝕜 → 𝕜} {t : 𝕜}
    (hg : ContinuousAt g t) (hI : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, g w = n) : ∀ᶠ w in 𝓝 t, g w = g t := by
  obtain ⟨n0, hn0⟩ := hI.self_of_nhds
  have hc : ∀ᶠ w in 𝓝 t, ‖g w - g t‖ < 1 := by
    filter_upwards [hg (Metric.ball_mem_nhds (g t) one_pos)] with w hw
    simpa [dist_eq_norm] using hw
  filter_upwards [hI, hc] with w hw hwc
  obtain ⟨n, hn⟩ := hw
  rw [hn, hn0] at hwc ⊢
  by_contra hne
  have h1 : n - n0 ≠ 0 := sub_ne_zero.2 (fun h => hne (by rw [h]))
  have h2 := hint _ h1
  push_cast at h2
  linarith

/-- A function constant near `t` has derivative zero there. -/
theorem deriv_eq_zero_of_eventually_eq {g : 𝕜 → 𝕜} {g' t : 𝕜} (hd : HasDerivAt g g' t)
    (he : ∀ᶠ w in 𝓝 t, g w = g t) : g' = 0 :=
  hd.unique ((hasDerivAt_const t (g t)).congr_of_eventuallyEq he)

end

section
open OSR OSR.Calculus Filter Topology

/-- An affine function that takes integer values on a neighbourhood is constant. -/
theorem slope_eq_zero_of_eventually_intValue {a b c t : ℝ}
    (h : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (c * (a + b * w)) = some k) : c * b = 0 := by
  by_contra hcb
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
  have hpos : 0 < |c * b| := abs_pos.2 hcb
  set δ := min (ε / 2) (1 / (2 * |c * b|)) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδc : |c * b| * δ ≤ 1 / 2 := by
    have := min_le_right (ε / 2) (1 / (2 * |c * b|))
    calc |c * b| * δ ≤ |c * b| * (1 / (2 * |c * b|)) := by gcongr
      _ = 1 / 2 := by field_simp
  obtain ⟨k1, hk1⟩ := hb (y := t) (by simp [hε])
  obtain ⟨k2, hk2⟩ := hb (y := t + δ) (by
    rw [Real.dist_eq, show t + δ - t = δ by ring, abs_of_pos hδpos]; exact hδε)
  rw [intValue?_eq_some_iff] at hk1 hk2
  have hdiff : ((k2 - k1 : ℤ) : ℝ) = c * b * δ := by push_cast; rw [← hk1, ← hk2]; ring
  have habs : |((k2 - k1 : ℤ) : ℝ)| < 1 := by
    rw [hdiff, abs_mul, abs_of_pos hδpos]; linarith
  have hk : k2 - k1 = 0 := by
    have : |k2 - k1| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.1 this
  rw [hk] at hdiff
  push_cast at hdiff
  have : c * b * δ ≠ 0 := mul_ne_zero hcb hδpos.ne'
  exact this hdiff.symm

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem eventually_ne_zero_of_neg_exponent {f:ℝ → ℝ} {y:ℝ} (k:ℤ) (hc:Continuous f) (h:k<0 → f y ≠ 0) :
    ∀ᶠ u in 𝓝 y, k<0 → f u ≠ 0 := by
  by_cases hk:k<0
  · filter_upwards [hc.continuousAt.eventually_ne (h hk)] with u hu using fun _ => hu
  · exact Eventually.of_forall (fun _ z => False.elim (hk z))

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open Lean.Parser.Tactic
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem one_le_norm_intCast_real (n : ℤ) (hn : n ≠ 0) : 1 ≤ ‖(n : ℝ)‖ := by
  rw [Int.norm_cast_real, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

theorem one_le_norm_intCast_complex (n : ℤ) (hn : n ≠ 0) : 1 ≤ ‖(n : ℂ)‖ := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_real]
  exact one_le_norm_intCast_real n hn

end

section
open Lean.Parser.Tactic
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [RCLike K]

theorem slope_eq_zero_of_eventually_int (sep : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : K)‖) {a b c t : K}
    (hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, c*(a+b*w) = n) : c*b = 0 := by
  have hd : HasDerivAt (fun w : K => c*(a+b*w)) (c*b) t := by
    simpa using (((hasDerivAt_id t).const_mul b).const_add a).const_mul c
  exact deriv_eq_zero_of_eventually_eq hd
    (eventually_eq_of_eventually_int_of_norm sep hd.continuousAt hi)

end

end OSR.Toolkit
