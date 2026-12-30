module

public import OSR.Heads.EllipticF
import OSR.FractionalPower.RealCounterexample

@[expose] public section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Heads Filter Topology

/-- A path to amplitude π visits π/2, where the radicand is negative when `1 < m`. -/
theorem not_realEllipticDomain_pi {m : ℝ} (hm : 1 < m) : ¬ RealEllipticDomain Real.pi m := by
  intro h
  have hh := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two] at hh
  linarith

/-- The source radicands are positive at zero, while the printed amplitude is π. -/
noncomputable def ellipticPathSample (s : String) : ℝ :=
  if s = "b" then -2 else if s = "c" then Real.pi + Real.pi / 2 else if s = "e" then Real.pi else 1

theorem eventually_pos_linear_sine : ∀ᶠ v in 𝓝 (0 : ℝ),
    0 < 1 + -2 * Real.sin (Real.pi + Real.pi / 2 + v) := by
  have h : Continuous fun v : ℝ => 1 + -2 * Real.sin (Real.pi + Real.pi / 2 + v) := by fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by norm_num [Real.sin_add, Real.sin_pi_div_two]))

theorem eventually_pos_quadratic_sine : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < 1 + -2 * Real.sin (Real.pi + v) ^ 2 := by
  have h : Continuous fun v : ℝ => 1 + -2 * Real.sin (Real.pi + v) ^ 2 := by fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by simp))

end OSR.Toolkit
