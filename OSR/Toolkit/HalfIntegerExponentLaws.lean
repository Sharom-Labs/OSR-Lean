module

public import OSR.FractionalPower.Toolkit
import OSR.FractionalPower.QuadraticToolkit

@[expose] public section
noncomputable section

/-! # Laws of powers with half an integer in the exponent. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Under the extension a power with exponent `3 / 2` is defined only where the principal square
root is differentiable, and the two are related as expected. -/
def ThreeHalvesPowerLaw (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ u : 𝕜, (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ (n < 0 → ¬ u = 0)) ∨ P.powDefined u (3 * 2⁻¹) →
    P.powDefined u 2⁻¹ ∧ I.rootDefined u 2 ∧ P.pow u 2⁻¹ ≠ 0 ∧ ∀ v, I.root v 2 = P.pow v 2⁻¹

theorem three_halves_not_int (n : ℤ) : (3 * 2⁻¹ : 𝕜) ≠ n := by
  intro h
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h' : (3 : 𝕜) = 2 * n := by field_simp at h; exact h
  have : (3 : ℤ) = 2 * n := by exact_mod_cast h'
  omega

/-- The derivative of a linear function over `sqrt f`. -/
theorem hasDerivAt_linear_div_const_mul_root {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (R : ThreeHalvesPowerLaw I P) {f : 𝕜 → 𝕜} {q' r s k t : 𝕜}
    (hu : (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ (n < 0 → ¬ f t = 0)) ∨
      P.powDefined (f t) (3 * 2⁻¹)) (hf : HasDerivAt f q' t) :
    HasDerivAt (fun v => (r + s * v) * (k * I.root (f v) 2)⁻¹)
      ((s * f t - (r + s * t) * (q' / 2)) * k⁻¹ * (P.pow (f t) (3 * 2⁻¹))⁻¹) t := by
  obtain ⟨h1, -, h3, h4⟩ := R _ hu
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hn := K.ne_zero _ _ h1
  simp only [h4]
  have h := ((hasDerivAt_line r s t).mul ((K.hasDerivAt_comp_div h1 hf).inv h3)).const_mul k⁻¹
  convert h using 1
  · funext v
    simp only [Pi.mul_apply, Pi.inv_apply, mul_inv]
    ring
  rw [K.pow_eq_pow_mul_zpow 1 hn (show (3 * 2⁻¹ : 𝕜) = 2⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; field_simp; norm_num),
    zpow_one]
  simp only [Pi.inv_apply]
  field_simp
  ring

omit [CharZero 𝕜] in
/-- A repeated quadratic is a multiple of the square of the linear factor with the same root. -/
theorem mul_linear_sq_eq_mul_quadratic {a b c d e : 𝕜} (h2 : (4 : 𝕜) ≠ 0) (hc : c ≠ 0)
    (h0 : b ^ 2 + -(4 * a * c) = 0) (h1 : 2 * c * d + -(b * e) = 0) (x : 𝕜) :
    c * (d + e * x) ^ 2 = e ^ 2 * (a + b * x + c * x ^ 2) := by
  apply mul_left_cancel₀ (mul_ne_zero h2 hc)
  linear_combination (2 * c * d + b * e + 4 * c * e * x) * h1 + e ^ 2 * h0

/-- A base at which a non-integer exponent is admitted admits every exponent. -/
def PowAddLawForNonintegerExponent (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ u m q : 𝕜, (∀ n, ¬ I.toInt? m = some n) → P.powDefined u m →
    P.powDefined u q ∧ P.pow u q ≠ 0 ∧ P.pow u (m + q) = P.pow u m * P.pow u q

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem real_pow_add_one {u : ℝ} (m : ℝ) (hu : u ≠ 0) :
    PowerExtension.real.pow u (m + 1) = PowerExtension.real.pow u m * u := by
  change u ^ (m + 1) = u ^ m * u
  exact Real.rpow_add_one hu m

end

end OSR.Toolkit
