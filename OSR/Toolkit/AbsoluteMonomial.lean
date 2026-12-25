module

public import OSR.FractionalPower.Semantics
import Mathlib.Analysis.Calculus.Deriv.Abs
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.MonomialTower

@[expose] public section

/-!
# Monomials with absolute values

`(c x^q)^n = |c|^n |x|^(q n)` for real numbers, and the substitution `y = |x|^r`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `|U| = s U` near a point where `U` is not 0. -/
theorem abs_eq_mul_near {U : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt U t) (h0 : U t ≠ 0) : ∃ s : ℝ, s ≠ 0 ∧ ∀ᶠ v in 𝓝 t, |U v| = s * U v := by
  rcases lt_or_gt_of_ne h0 with h | h
  · exact ⟨-1, by norm_num, (hc.eventually_lt_const h).mono fun v hv => by rw [abs_of_neg hv]; ring⟩
  · exact ⟨1, one_ne_zero, (hc.eventually_const_lt h).mono fun v hv => by rw [abs_of_pos hv, one_mul]⟩

/-- `(c x^q)^n = |c|^n |x|^(q n)` where the powers have a value and `n` is no integer. -/
theorem abs_monomial {c x q n : ℝ} (hn : ¬∃ k : ℤ, n = k) (h1 : PowerExt.real.powDefined x q)
    (h2 : PowerExt.real.powDefined (c * PowerExt.real.pow x q) n) :
    c ≠ 0 ∧ x ≠ 0 ∧ PowerExt.real.pow (c * PowerExt.real.pow x q) n = PowerExt.real.pow |c| n * PowerExt.real.pow |x| (n * q) := by
  have x0 := Laws.real.pow.ne_zero _ _ h1
  have hu : 0 < c * PowerExt.real.pow x q := h2.resolve_right fun h => hn h.2
  have c0 := left_ne_zero_of_mul hu.ne'
  refine ⟨c0, x0, ?_⟩
  have e : c * PowerExt.real.pow x q = |c| * PowerExt.real.pow |x| q := by
    rw [← abs_of_pos hu, abs_mul]
    congr 1
    rcases h1 with h | ⟨_, k, rfl⟩
    · have h3 : 0 < PowerExt.real.pow x q := Real.rpow_pos_of_pos h _
      rw [abs_of_pos h, abs_of_pos h3]
    · rw [Laws.real.pow.pow_int, Laws.real.pow.pow_int, abs_zpow]
  rw [e, mul_comm n q]
  exact (MonomialAt.real (abs_pos.2 c0) (abs_pos.2 x0) q).pow n

/-- The substitution `y = |x|^r` for a real `r ≠ 0`. -/
theorem abs_root_deriv {x r : ℝ} (x0 : x ≠ 0) :
    HasStrictDerivAt (fun w : ℝ => PowerExt.real.pow |w| r) (r * PowerExt.real.pow |x| r * x⁻¹) x := by
  have h : HasStrictDerivAt (fun w : ℝ => |w|) (SignType.sign x : ℝ) x := hasStrictDerivAt_abs x0
  have a0 := abs_ne_zero.2 x0
  refine (strict_pow Laws.real.pow h (.inl (abs_pos.2 x0) : PowerExt.real.powDefined |x| r)).congr_deriv ?_
  have e : (SignType.sign x : ℝ) * |x| = x := sign_mul_abs x
  have e2 : (SignType.sign x : ℝ) = x * |x|⁻¹ := by rw [eq_mul_inv_iff_mul_eq₀ a0, e]
  have e3 : |x| ^ 2 = x ^ 2 := sq_abs x
  rw [e2]
  generalize PowerExt.real.pow |x| r = Z
  generalize |x| = y at *
  field_simp
  linear_combination -(Z * r) * e3

/-- `(d x)^m/|d x|^m` is constant near a point where it has a value. -/
theorem abs_power_ratio {d t m : ℝ} (h : PowerExt.real.powDefined (d * t) m) :
    ∀ᶠ v in 𝓝 t, PowerExt.real.pow (d * v) m * (PowerExt.real.pow (|d| * |v|) m)⁻¹ =
      PowerExt.real.pow (d * t) m * (PowerExt.real.pow (|d| * |t|) m)⁻¹ := by
  have hc : ContinuousAt (fun v : ℝ => d * v) t := by fun_prop
  have u0 := Laws.real.pow.ne_zero _ _ h
  have hz : ∀ᶠ v in 𝓝 t, d * v ≠ 0 := hc.eventually_ne u0
  simp only [← abs_mul]
  rcases h with h | ⟨_, k, rfl⟩
  · have key : ∀ v, 0 < d * v → PowerExt.real.pow (d * v) m * (PowerExt.real.pow |d * v| m)⁻¹ = 1 := fun v hv => by
      rw [abs_of_pos hv, mul_inv_cancel₀]
      exact (Real.rpow_pos_of_pos hv _).ne'
    filter_upwards [hc.eventually_const_lt h] with v hv
    rw [key v hv, key t h]
  · obtain ⟨s, s0, hs⟩ := abs_eq_mul_near hc u0
    have key : ∀ v, d * v ≠ 0 → |d * v| = s * (d * v) → PowerExt.real.pow (d * v) k * (PowerExt.real.pow |d * v| k)⁻¹ = (s ^ k)⁻¹ := fun v h0 hv => by
      rw [hv]
      generalize d * v = u at h0 ⊢
      rw [Laws.real.pow.pow_int, Laws.real.pow.pow_int, mul_zpow, mul_inv, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero k h0), mul_one]
    filter_upwards [hs, hz] with v hv h0
    rw [key v h0 hv, key t u0 hs.self_of_nhds]

end OSR.Toolkit
