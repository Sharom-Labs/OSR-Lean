module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter08.Section08_06.LemmasGammaAndIncompleteGammaPowers

@[expose] public section
noncomputable section

/-! The incomplete gamma function `Γ(s, w)` times a power of `w`: where it is defined, and `hasDerivAt_mul_pow_neg_mul_incompleteGamma`, the derivative of `N(x) w(x)^(-s) Γ(s, w(x))` for `N` proportional to `w^s`. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem mem_realIncompleteGammaDomain_of_pos_int (k : ℤ) (hk : (0 : ℝ) < k) (z : ℝ) : z ∈ realIncompleteGammaDomain k := by
  have h : 0 < k := by exact_mod_cast hk
  refine .inr ⟨(k - 1).toNat, ?_⟩
  have h2 : (((k - 1).toNat : ℤ) : ℝ) = ((k - 1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
  push_cast at h2
  rw [h2]
  ring

theorem mem_incompleteGammaDomain_of_pos_int (k : ℤ) (hk : (0 : ℂ).re < (k : ℂ).re) (z : ℂ) : z ∈ incompleteGammaDomain k := by
  have h : 0 < k := by simpa using hk
  refine .inr ⟨(k - 1).toNat, ?_⟩
  have h2 : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg (by omega)]
  push_cast at h2
  rw [h2]
  ring

/-- The derivative of `N w^(-s) Γ(s, w)` where `N' / N = s w' / w`. -/
theorem hasDerivAt_mul_pow_neg_mul_incompleteGamma {Γ : 𝕜 → 𝕜 → 𝕜} {D : 𝕜 → Set 𝕜} (gp : Rubi.Section08_06.IncompleteGammaPowerLaws I P Γ D)
    (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {N w : 𝕜 → 𝕜} {N' w' s t : 𝕜}
    (hN : HasDerivAt N N' t) (hw : HasDerivAt w w' t) (hD : w t ∈ D s) (hs : P.powDefined (w t) s)
    (h : N' * w t = s * w' * N t) :
    HasDerivAt (fun v => N v * (P.pow (w v) s)⁻¹ * Γ s (w v))
      (-(N t * I.exp (-w t) * w' * (w t)⁻¹)) t := by
  have h0 := K.ne_zero _ _ hs
  have h1 := A.ne_zero _ _ hs
  have e : P.pow (w t) (s + -1) = P.pow (w t) s * (w t)⁻¹ := by
    simpa using K.pow_add_int (w t) s (-1) h0
  have H := (hN.fun_mul ((K.hasDerivAt_comp_div hs hw).fun_inv h1)).fun_mul
    ((gp.deriv s _ hD h0).2.comp t hw)
  refine H.congr_deriv ?_
  simp only [Function.comp, e]
  rw [show N' = s * w' * N t * (w t)⁻¹ by rw [← h, mul_inv_cancel_right₀ h0]]
  field_simp
  ring

end

end OSR.Toolkit
