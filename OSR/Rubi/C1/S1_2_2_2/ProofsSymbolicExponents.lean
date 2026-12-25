module

public import OSR.Rubi.C1.S1_2_2_2.Stated
public import OSR.Rubi.C1.S1_2_2_2.Stated4
public import OSR.Rubi.C1.S1_2_2_2.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.2.2: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_2_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule44.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule44] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  have c0 : u1 * v1⁻¹ ≠ 0 := fun h0 => (Laws.complexWith E).pow.ne_zero _ _ (show (PowerExt.complexWith E).powDefined (u0 + u1 * t) m by
    have := hF.self_of_nhds; simp only [this]) (by rw [hu, h0, zero_mul])
  obtain ⟨ω, hω⟩ := ratio_near_complex E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop) c0
    (hF.mono fun v hv => ⟨hu v, by simp only [hv], hv.2⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  rw [w2]
  have e4 : ∀ z, (PowerExt.complexWith E).pow z (2 * 2) = z ^ 4 := fun z => by
    have := (Laws.complexWith E).pow.pow_int z 4; norm_num at this ⊢; exact_mod_cast this
  have d4 : (∃ n : ℤ, (2 * 2 : ℂ) = n ∧ (n < 0 → ¬v0 + v1 * v = 0)) := ⟨4, by norm_num, by norm_num⟩
  simp only [e4]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, d4, true_or, and_self], by field_simp⟩

theorem rule44_corrected_v2fractional_real : CRule.HoldsFX rule44_corrected.heads rule44_corrected .real := by
  refine ⟨by simp [Supported, rule44_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule44, rule44_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and] at hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "b" = b, env "v0" = v0, env "v1" = v1, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  obtain ⟨ω, hω⟩ := ratio_near_real E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop)
    (hF.mono fun v hv => ⟨hu v, by simp only [hv]⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  rw [w2]
  have e4 : ∀ z, (PowerExt.realWith E).pow z (2 * 2) = z ^ 4 := fun z => by
    have := (Laws.realWith E).pow.pow_int z 4; norm_num at this ⊢; exact_mod_cast this
  have d4 : (∃ n : ℤ, (2 * 2 : ℝ) = n ∧ (n < 0 → ¬v0 + v1 * v = 0)) := ⟨4, by norm_num, by norm_num⟩
  simp only [e4]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, d4, true_or, and_self], by field_simp⟩

theorem rule6_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    : AntiderivSubstHoldsF I P "x" cs rule6.body rule6.result rule6.integrals rule6.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  simp only [rule6] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "b" = b, env "c" = c, env "p" = p at hm hF ⊢
  refine ⟨2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, by simp, ?_, ?_⟩
  · simp only [hv, h4, h1, and_self]
  · rw [h2, h4]
    field_simp

theorem rule6_fractional_real : rule6.HoldsF .real := by
  refine rule6_subst Laws.real (fun env hc v h => ?_)
  simp only [rule6] at hc
  read_rule at hc
  exact Laws.real.odd_pow hc h

theorem rule6_fractional_complex : rule6.HoldsF .complex := by
  refine rule6_subst Laws.complex (fun env hc v h => ?_)
  simp only [rule6] at hc
  read_rule at hc
  exact Laws.complex.odd_pow hc h

theorem rule6_real_exponent_fractional_real : rule6_real_exponent.HoldsF .real := by
  refine rule6_subst Laws.real (fun env hc v h => ?_)
  simp only [rule6_real_exponent] at hc
  read_rule at hc
  exact pow_eq_square_real Interp.real.ext hc h

end OSR.Rubi.S1_2_2_2
