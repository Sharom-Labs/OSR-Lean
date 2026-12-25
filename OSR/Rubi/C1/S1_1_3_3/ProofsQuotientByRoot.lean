module

public import OSR.Rubi.C1.S1_1_3_3.Stated
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.3.3: x over a root

Rules with `y = x^(n/k)/D^(1/k)`, by `Laws.subst_local`.
-/

namespace OSR.Rubi.S1_1_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule6_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals rule6.substs := by
  refine L.subst_value fun env hc => ?_
  simp only [rule6] at hc ⊢
  read_rule at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at hc ⊢
  obtain ⟨hp, ⟨z, rfl⟩, a0⟩ := hc
  have zc : (z : 𝕜) ≠ 0 := fun h => by simp [h] at hp
  have z0 : z ≠ 0 := Int.cast_ne_zero.1 zc
  simp only [L.pow.pow_int, one_mul]
  refine ⟨1, fun v => v * (P.pow (a + b * v ^ z) (z : 𝕜)⁻¹)⁻¹, fun v => rfl, fun t hF => ?_⟩
  obtain ⟨⟨h0, h1⟩, h2⟩ := hF.self_of_nhds
  have v0 := L.pow.ne_zero _ _ h0
  obtain ⟨h3, h4⟩ := L.alg.mul_int _ _ (-1) h1
  have e : p * ((-1 : ℤ) : 𝕜) = (z : 𝕜)⁻¹ := by
    push_cast
    field_simp
    linear_combination -hp
  rw [e] at h3 h4
  obtain ⟨D0, R0, e1, d1⟩ := L.over_root (a := a) (b := b) z0 (.inl v0) h3
  have e2 : c + -1 * (b * c + -1 * a * d) * (t * (P.pow (a + b * t ^ z) (z : 𝕜)⁻¹)⁻¹) ^ z =
      a * (c + d * t ^ z) * (a + b * t ^ z)⁻¹ := by
    rw [e1, eq_mul_inv_iff_mul_eq₀ D0]
    field_simp
    ring
  have y0 := L.pow.int_defined _ z (mul_ne_zero v0 (inv_ne_zero R0))
  have c0 : c + d * t ^ z ≠ 0 := by simp_all only [ne_eq, not_false_eq_true]
  refine ⟨_, ?_, d1, mul_ne_zero (mul_ne_zero a0 (inv_ne_zero R0)) (inv_ne_zero D0), ?_, ?_, fun w => by simp⟩
  · simp only [h0, h3, R0, zc, not_false_eq_true, and_self, or_true]
  · simp only [y0, e2, mul_eq_zero, inv_eq_zero, a0, c0, D0, or_self, not_false_eq_true, and_self]
  · rw [e2, h4, zpow_neg_one, inv_inv]
    field_simp

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_subst Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_subst Laws.complex

end OSR.Rubi.S1_1_3_3
