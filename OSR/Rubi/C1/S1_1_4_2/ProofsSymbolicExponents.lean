module

public import OSR.Rubi.C1.S1_1_4_2.Stated3
public import OSR.Rubi.C1.S1_1_4_2.StatedSymbolicExponents
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.4.2: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_1_4_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule24.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule24] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "v0" = v0, env "v1" = v1, env "j" = j, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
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
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self], by field_simp⟩

theorem rule24_corrected_v2fractional_real : CRule.HoldsFX rule24_corrected.heads rule24_corrected .real := by
  refine ⟨by simp [Supported, rule24_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule24, rule24_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and] at hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "m" = m, env "a" = a, env "v0" = v0, env "v1" = v1, env "j" = j, env "b" = b, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2⟩ := hc
  have hu : ∀ v, u0 + u1 * v = u1 * v1⁻¹ * (v0 + v1 * v) := fun v => by field_simp; linear_combination h1
  obtain ⟨ω, hω⟩ := ratio_near_real E (m := m) (u := fun v => u0 + u1 * v) (v := fun v => v0 + v1 * v) (x := t) (by fun_prop)
    (hF.mono fun v hv => ⟨hu v, by simp only [hv]⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨w0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  rw [w2]
  refine ⟨⟨((hasStrictDerivAt_id v).const_mul v1 |>.const_add v0).congr_deriv (mul_one _), h2⟩,
    ⟨⟨by simp only [hv], w1, mul_ne_zero h2 w3⟩, by field_simp⟩, by simp only [hv, w1, and_self], by field_simp⟩

end OSR.Rubi.S1_1_4_2
