module

public import OSR.Interp
import OSR.Core.FractionalEntry

@[expose] public section
noncomputable section

/-! # Section 4.7.6: integration by parts for `L ^ m * S ^ n * g` with integer exponents. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Integration by parts for `L ^ m * S ^ n * g`, where `g` is a multiple of the derivative of
`S`: rules 6 to 9 and 21 to 24 for integer exponents.  `K` is the constant factor of the result. -/
theorem Section04_07_06.hasDerivAt_zpow_mul_zpow_parts {L S Φ : 𝕜 → 𝕜} {l s g K t : 𝕜} {m n : ℤ} (hL : HasDerivAt L l t)
    (hS : HasDerivAt S s t) (hm : 0 < m) (h0 : S t ≠ 0 ∨ 0 ≤ n) (hK : (n + 1) * s * K = g)
    (hΦ : HasDerivAt Φ (L t ^ (m + -1) * S t ^ (n + 1)) t) :
    HasDerivAt (fun x => L x ^ m * S x ^ (n + 1) * K + -(l * m * K * Φ x))
      (L t ^ m * S t ^ n * g) t := by
  have h1 := (hasDerivAt_zpow m (L t) (.inr hm.le)).comp t hL
  have h2 := (hasDerivAt_zpow (n + 1) (S t) (h0.imp_right (by omega))).comp t hS
  refine (((h1.mul h2).mul_const K).add (hΦ.const_mul _).neg).congr_deriv ?_
  simp only [Function.comp_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one,
    ← sub_eq_add_neg, ← hK]
  ring

/-- The derivative of `u + v x`. -/
theorem Section04_07_06.hasDerivAt_affine (u v t : 𝕜) : HasDerivAt (fun x => u + v * x) v t := by
  simpa using ((hasDerivAt_id' t).const_mul v).const_add u

/-- The condition `m > 0`, read in the integers. -/
theorem Section04_07_06.int_pos_of_lt {I : FieldInterpretation 𝕜} (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {v : 𝕜}
    {m : ℤ} (hv : v = m) (h : I.lt 0 v) : 0 < m := by
  exact_mod_cast (hlt 0 m).1 (by simpa [hv] using h)

end

end OSR.Rubi
