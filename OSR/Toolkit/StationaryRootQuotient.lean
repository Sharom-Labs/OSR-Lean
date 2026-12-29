module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RootQuotient

@[expose] public section

/-! A square-root quotient of proportional affine functions is locally constant on the
source domain. Keep the actual roots in the coefficient, so no choice of sign is imposed. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Definedness and the nonzero denominator are enough; the numerator may vanish identically. -/
theorem InterpretationLaws.eventually_const_of_proportional_affine_root_quotient
    (L : InterpretationLaws I P) {d e f g t : 𝕜} (hdet : e * f + -(d * g) = 0)
    (h : ∀ᶠ v in 𝓝 t, I.rootDefined (d + e * v) 2 ∧ I.rootDefined (f + g * v) 2 ∧
      I.root (f + g * v) 2 ≠ 0) :
    ∀ᶠ v in 𝓝 t, I.root (d + e * v) 2 * (I.root (f + g * v) 2)⁻¹ =
      I.root (d + e * t) 2 * (I.root (f + g * t) 2)⁻¹ := by
  have hn x (hr : I.rootDefined (f + g * x) 2) (h₀ : I.root (f + g * x) 2 ≠ 0) :
      f + g * x ≠ 0 := L.root_sq _ hr ▸ pow_ne_zero 2 h₀
  have hV := hn t h.self_of_nhds.2.1 h.self_of_nhds.2.2
  have H x : (d + e * x) * (f + g * t) = (d + e * t) * (f + g * x) := by
    linear_combination (x - t) * hdet
  let k := (d + e * t) / (f + g * t)
  have hk x : d + e * x = k * (f + g * x) := by
    dsimp [k]
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hV).2 (H x)
  by_cases h₀ : k = 0
  · have hzero x (hx : I.rootDefined (d + e * x) 2) : I.root (d + e * x) 2 = 0 := by
      apply (pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)).1
      rw [L.root_sq _ hx, hk, h₀, zero_mul]
    filter_upwards [h] with v hv
    rw [hzero v hv.1, hzero t h.self_of_nhds.1, zero_mul, zero_mul]
  · have hU : d + e * t ≠ 0 := by rw [hk]; exact mul_ne_zero h₀ hV
    refine eventually_const_of_sq ?_ h₀ ?_
    · have hN : ContinuousAt (fun v : 𝕜 => d + e * v) t := by fun_prop
      have hD : ContinuousAt (fun v : 𝕜 => f + g * v) t := by fun_prop
      exact (L.continuousAt_root_comp hN ⟨h.self_of_nhds.1, hU⟩).mul
        ((L.continuousAt_root_comp hD ⟨h.self_of_nhds.2.1, hV⟩).inv₀ h.self_of_nhds.2.2)
    · filter_upwards [h] with v hv
      rw [mul_pow, inv_pow, L.root_sq _ hv.1, L.root_sq _ hv.2.1, hk v, mul_assoc,
        mul_inv_cancel₀ (hn _ hv.2.1 hv.2.2), mul_one]

end OSR.Toolkit
