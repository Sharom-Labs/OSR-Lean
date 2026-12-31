module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogRealCharts

@[expose] public noncomputable section

/-! # Real rational logarithmic kernels with real letters -/

namespace OSR.RubiExtension.Logarithms

/-- For real letters, the fold's only possible singularities are the source
pole and the active log roots. This proof uses no complex argument. -/
theorem real_finite_letters_cover {ι : Type} (letters : Finset ι)
    (β r : ι → ℝ) {T L : ℝ → ℝ} {x τ a : ℝ}
    (hT : HasDerivAt T τ x) (ha : T x ≠ a) (hr : ∀ j ∈ letters, T x ≠ r j)
    (hL : HasDerivAt L (∑ j ∈ letters, β j*(τ/(T x-r j))) x) :
    ∃ F : ℝ → ℝ, HasDerivAt F (L x*(τ/(T x-a))) x := by
  classical
  let E := fun t => Real.log (T t-a)
  have dE : HasDerivAt E (τ/(T x-a)) x := by
    apply ((Real.hasDerivAt_log (sub_ne_zero.2 ha)).comp x (hT.sub_const a)).congr_deriv
    ring
  have h (j : ι) (hj : j ∈ letters) : ∃ B G : ℝ → ℝ,
      HasDerivAt B (τ/(T x-r j)) x ∧ HasDerivAt G (B x*(τ/(T x-a))) x := by
    by_cases hja : r j = a
    · refine ⟨E, (fun t => (E t)^2/2), ?_, ?_⟩
      · simpa only [hja] using dE
      · apply ((dE.pow 2).div_const 2).congr_deriv
        simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    · obtain ⟨hB,hG⟩ := folded_real_pole_pair hT hja ha (hr j hj)
      exact ⟨_,_,hB,hG.congr_deriv (by ring)⟩
  have h' (j : ι) : ∃ B G : ℝ → ℝ, j ∈ letters →
      HasDerivAt B (τ/(T x-r j)) x ∧ HasDerivAt G (B x*(τ/(T x-a))) x := by
    by_cases hj : j ∈ letters
    · obtain ⟨B,G,d⟩ := h j hj
      exact ⟨B,G,fun _ => d⟩
    · exact ⟨0,0,fun hh => (hj hh).elim⟩
  choose B G hBG using h'
  exact ⟨_, simple_pole_with_letters letters β B G E _ hL
    (fun j hj => (hBG j hj).1) (fun j hj => (hBG j hj).2) dE⟩

end OSR.RubiExtension.Logarithms
