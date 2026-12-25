module

public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.1.1: linear substitution that removes a term

Rules with `y = α + β x`.
-/

namespace OSR.Rubi.S1_2_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule18_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I)
    (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals rule18.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule18] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨hp, c0, D0⟩ := hc
  have K0 : -4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) c0) (inv_ne_zero D0)
  have hK : (∃ k : ℤ, p = k) ∨ I.lt 0 (-4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹) := hp.imp id fun h => by
    have := O.lt_mul _ _ (O.lt_nat 4 (by norm_num)) (O.lt_inv _ h.2)
    have e : -4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = ((4 : ℕ) : 𝕜) * (4 * a + -1 * b ^ 2 * c⁻¹)⁻¹ := by
      have : 4 * a + -1 * b ^ 2 * c⁻¹ ≠ 0 := fun h => D0 (by field_simp at h; linear_combination -h)
      have h2 : 4 * a + -1 * b ^ 2 * c⁻¹ = -(b ^ 2 + -1 * 4 * a * c) * c⁻¹ := by field_simp; ring
      rw [h2]; push_cast; field_simp
    rwa [e]
  have hd : ∀ v, HasStrictDerivAt (fun w => b + 2 * c * w) (2 * c) v := fun v =>
    (((hasStrictDerivAt_id v).const_mul (2 * c)).const_add b).congr_deriv (by simp)
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero c0
  refine ⟨1 * (2 * c * P.pow (-4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹) p)⁻¹, fun _ => 2 * c, ?_⟩
  filter_upwards [hF] with v h1
  have e1 : 1 + -1 * (b + 2 * c * v) ^ 2 * (b ^ 2 + -1 * 4 * a * c)⁻¹ =
      -4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * v + c * v ^ 2) := by
    linear_combination -(mul_inv_cancel₀ D0)
  have h2 := O.scale_mul _ _ _ hK K0 h1
  obtain ⟨k1, -, k3⟩ := O.scale _ _ _ hK h2
  rw [e1, k3]
  have k4 := L.alg.ne_zero _ _ k1
  refine ⟨⟨hd v, c2⟩, ⟨⟨⟨D0, k1⟩, mul_ne_zero c2 k4⟩, rfl⟩, ⟨D0, h2⟩, ?_⟩
  generalize P.pow (-4 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹) p = K at k4 ⊢
  field_simp

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_subst Laws.real (.real _) NearLaws.real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_subst Laws.complex (.complex _) NearLaws.complex

end OSR.Rubi.S1_2_1_1
