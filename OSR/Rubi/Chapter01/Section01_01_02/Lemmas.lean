module

public import OSR.Interp
import OSR.Core.FractionalEntry
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section
noncomputable section

/-! # Section 1.1.2: signs of an exponent, and squares near 1 -/

namespace OSR.Rubi.Section01_01_02

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The exponents ruled out by the order conditions. -/
theorem real_exponent_ne_zero_of_order_condition (p : ℝ) : (FieldInterpretation.real.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
    (FieldInterpretation.real.lt p (-1) → p + 1 ≠ 0) := by
  simp only [FieldInterpretation.real]
  exact ⟨fun h => ⟨h.ne', by positivity, by positivity⟩,
    fun h h0 => by linarith⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- `-1` is not a nonnegative integer. -/
theorem neg_one_not_nonneg_integer : ¬∃ n : ℤ, intValue? (-1 : 𝕜) = some n ∧ 0 ≤ n := by
  rintro ⟨n, h, hn⟩
  have h1 : n = -1 := by exact_mod_cast ((intValue?_eq_some_iff _ _).1 h).symm
  omega

theorem eventually_sq_pos_near_one : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x ^ 2 :=
  (continuous_pow 2).continuousAt.eventually (lt_mem_nhds (by norm_num))

theorem eventually_sq_mem_slitPlane_near_one : ∀ᶠ x in 𝓝 (1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
  (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

end

end OSR.Rubi.Section01_01_02
