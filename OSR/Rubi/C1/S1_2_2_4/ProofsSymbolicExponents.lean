module

public import OSR.Rubi.C1.S1_2_2_4.Stated
public import OSR.Rubi.C1.S1_2_2_4.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.2.4: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_2_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule7_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    : AntiderivSubstHoldsF I P "x" cs listRule7.body listRule7.result listRule7.integrals listRule7.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  simp only [listRule7] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hm hF ⊢
  refine ⟨2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, by simp, ?_, ?_⟩
  · simp only [hv, h4, h1, and_self]
  · rw [h2, h4]
    field_simp

theorem listRule7_fractional_real : listRule7.HoldsF .real := by
  refine listRule7_subst Laws.real (fun env hc v h => ?_)
  simp only [listRule7] at hc
  read_rule at hc
  exact Laws.real.odd_pow hc h

theorem listRule7_fractional_complex : listRule7.HoldsF .complex := by
  refine listRule7_subst Laws.complex (fun env hc v h => ?_)
  simp only [listRule7] at hc
  read_rule at hc
  exact Laws.complex.odd_pow hc h

theorem listRule7_real_exponent_fractional_real : listRule7_real_exponent.HoldsF .real := by
  refine listRule7_subst Laws.real (fun env hc v h => ?_)
  simp only [listRule7_real_exponent] at hc
  read_rule at hc
  exact pow_eq_square_real Interp.real.ext hc h

theorem rule3_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    (hq : ∀ env : String → 𝕜, Conds I P env cs → ∀ v, v ≠ 0 → ∀ q, P.powDefined (env "e" * v ^ 2) q →
      P.powDefined (env "e") ((env "m" + -1 * 1) * 2⁻¹) ∧ P.powDefined (env "e" * v ^ 2) (q + (env "m" + -1 * 1) * 2⁻¹) ∧
      P.pow (env "e" * v ^ 2) (q + (env "m" + -1 * 1) * 2⁻¹) =
        P.pow (env "e" * v ^ 2) q * (P.pow (env "e") ((env "m" + -1 * 1) * 2⁻¹) * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹)))
    : AntiderivSubstHoldsF I P "x" cs rule3.body rule3.result rule3.integrals rule3.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  have hk := hq env hc
  simp only [rule3] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hm hF hk ⊢
  refine ⟨(2 * P.pow e ((m + -1 * 1) * 2⁻¹))⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  obtain ⟨k1, k2, k3⟩ := hk v v0 q (by simp only [hv])
  have k4 := L.alg.ne_zero _ _ k1
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, ?_, ?_, ?_⟩
  · simp only [k1, k4, mul_eq_zero, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, and_self, one_mul]
  · simp only [hv, h4, k2, or_true, and_self]
  · rw [h2, h4, k3]
    generalize P.pow e ((m + -1 * 1) * 2⁻¹) = K at *
    generalize P.pow (v ^ 2) ((m + -1 * 1) * 2⁻¹) = K' at *
    field_simp

theorem rule3_fractional_real : rule3.HoldsF .real := by
  refine rule3_subst Laws.real (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rule3] at hc
  all_goals read_rule at hc
  · exact Laws.real.odd_pow hc.1 h
  · exact Laws.real.pow_add_scale hc.1 h

theorem rule3_fractional_complex : rule3.HoldsF .complex := by
  refine rule3_subst Laws.complex (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rule3] at hc
  all_goals read_rule at hc
  · exact Laws.complex.odd_pow hc.1 h
  · exact Laws.complex.pow_add_scale hc.1 h

theorem rule3_real_exponent_fractional_real : rule3_real_exponent.HoldsF .real := by
  refine rule3_subst Laws.real (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rule3_real_exponent] at hc
  all_goals read_rule at hc
  · exact pow_eq_square_real Interp.real.ext hc.1 h
  · exact hc.2.1.elim (fun h1 => Laws.real.pow_add_scale h1 h) fun h1 => pow_add_scale_real Interp.real.ext h1 (by positivity)

theorem rule4_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    (hq : ∀ env : String → 𝕜, Conds I P env cs → ∀ v, v ≠ 0 → ∀ q, P.powDefined (env "e" * v ^ 2) q →
      P.powDefined (env "e") ((env "m" + -1 * 1) * 2⁻¹) ∧ P.powDefined (env "e" * v ^ 2) (q + (env "m" + -1 * 1) * 2⁻¹) ∧
      P.pow (env "e" * v ^ 2) (q + (env "m" + -1 * 1) * 2⁻¹) =
        P.pow (env "e" * v ^ 2) q * (P.pow (env "e") ((env "m" + -1 * 1) * 2⁻¹) * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹)))
    : AntiderivSubstHoldsF I P "x" cs rule4.body rule4.result rule4.integrals rule4.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  have hk := hq env hc
  simp only [rule4] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at hm hF hk ⊢
  refine ⟨(2 * P.pow e ((m + -1 * 1) * 2⁻¹))⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  obtain ⟨k1, k2, k3⟩ := hk v v0 q (by simp only [hv])
  have k4 := L.alg.ne_zero _ _ k1
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, ?_, ?_, ?_⟩
  · simp only [k1, k4, mul_eq_zero, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, and_self, one_mul]
  · simp only [hv, h4, k2, or_true, and_self]
  · rw [h2, h4, k3]
    generalize P.pow e ((m + -1 * 1) * 2⁻¹) = K at *
    generalize P.pow (v ^ 2) ((m + -1 * 1) * 2⁻¹) = K' at *
    field_simp

theorem rule4_fractional_real : rule4.HoldsF .real := by
  refine rule4_subst Laws.real (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rule4] at hc
  all_goals read_rule at hc
  · exact Laws.real.odd_pow hc.1 h
  · exact Laws.real.pow_add_scale hc.1 h

theorem rule4_fractional_complex : rule4.HoldsF .complex := by
  refine rule4_subst Laws.complex (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rule4] at hc
  all_goals read_rule at hc
  · exact Laws.complex.odd_pow hc.1 h
  · exact Laws.complex.pow_add_scale hc.1 h

theorem rule4_real_exponent_fractional_real : rule4_real_exponent.HoldsF .real := by
  refine rule4_subst Laws.real (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rule4_real_exponent] at hc
  all_goals read_rule at hc
  · exact pow_eq_square_real Interp.real.ext hc.1 h
  · exact hc.2.1.elim (fun h1 => Laws.real.pow_add_scale h1 h) fun h1 => pow_add_scale_real Interp.real.ext h1 (by positivity)

end OSR.Rubi.S1_2_2_4
