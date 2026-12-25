module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.AbsoluteRatios

@[expose] public section

/-!
# `(b G^N)^p` as a constant times `(G / φ)^(N p)`

RUBI's free factor `φ` divides the base `G` of a power. With integers `N` and `M`, the quotient of `(b G^N)^(p - M)`
and `(G / φ)^(N (p - M))` times `(b φ^N)^M` is the factor between `(b G^N)^p` and `(G / φ)^(N p)`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

theorem mul_pow_shift_integer_exponent {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {b G φ p v : 𝕜} {N M : ℤ} (φ0 : φ ≠ 0) (h : P.powDefined (b * P.pow G N) p) (hz : P.powDefined (G * φ⁻¹) (N * p)) :
    P.powDefined (b * P.pow φ N) M ∧ P.powDefined (b * P.pow G N) (p + -1 * M) ∧
      P.powDefined (G * φ⁻¹) (N * (p + -1 * M)) ∧
      P.pow (b * P.pow φ N) M * P.pow (b * P.pow G N) (p + -1 * M) * (P.pow (G * φ⁻¹) (N * (p + -1 * M)))⁻¹ *
        (v * P.pow (G * φ⁻¹) (N * p)) = v * P.pow (b * P.pow G N) p := by
  have B0 := L.pow.ne_zero _ _ h
  have W0 := L.pow.ne_zero _ _ hz
  have G0 := left_ne_zero_of_mul W0
  have b0 := left_ne_zero_of_mul B0
  have e1 : p + -1 * (M : 𝕜) = p + ((-M : ℤ) : 𝕜) := by push_cast; ring
  have e2 : (N : 𝕜) * (p + -1 * M) = N * p + ((-(N * M) : ℤ) : 𝕜) := by push_cast; ring
  have n1 := zpow_ne_zero N φ0
  have n2 := zpow_ne_zero N G0
  have eφ := L.pow.pow_int φ N
  have eG := L.pow.pow_int G N
  rw [e2, e1]
  refine ⟨L.pow.int_defined _ M (by rw [eφ]; exact mul_ne_zero b0 n1), L.pow.shift_defined _ _ _ h, L.pow.shift_defined _ _ _ hz, ?_⟩
  rw [L.pow.pow_add_int _ _ _ B0, L.pow.pow_add_int _ _ _ W0, L.pow.pow_int _ M]
  have X0 := L.alg.ne_zero _ _ h
  have Y0 := L.alg.ne_zero _ _ hz
  generalize P.pow (b * P.pow G N) p = X at *
  generalize P.pow (G * φ⁻¹) (N * p) = Y at *
  rw [eφ, eG, zpow_neg, zpow_neg, zpow_mul, mul_zpow G, inv_zpow, mul_zpow, mul_zpow, mul_zpow, inv_zpow]
  have m0 := zpow_ne_zero M b0
  have m1 := zpow_ne_zero M n1
  have m2 := zpow_ne_zero M n2
  field_simp

theorem abs_zpow_rpow_eq_mul_rescaled {G φ p : ℝ} (N : ℤ) (φ0 : φ ≠ 0) :
    |G ^ N| ^ p = |φ| ^ (N * p) * |G * φ⁻¹| ^ (N * p) := by
  rw [abs_zpow, ← Real.rpow_intCast, ← Real.rpow_mul (abs_nonneg _), ← abs_mul_rpow, mul_comm φ, inv_mul_cancel_right₀ φ0]

end OSR.Toolkit
