module

public import OSR.Rubi.C1.S1_1_2_4.Stated
public import OSR.Rubi.C1.S1_1_2_4.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.1.2.4: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_1_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    : AntiderivSubstHoldsF I P "x" cs rule4.body rule4.result rule4.integrals rule4.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  simp only [rule4] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at hm hF ⊢
  refine ⟨2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, by simp, ?_, ?_⟩
  · simp only [hv, h1, and_self]
  · rw [h2]
    field_simp

theorem rule4_fractional_real : rule4.HoldsF .real := by
  refine rule4_subst Laws.real (fun env hc v h => ?_)
  simp only [rule4] at hc
  read_rule at hc
  exact Laws.real.odd_pow hc h

theorem rule4_fractional_complex : rule4.HoldsF .complex := by
  refine rule4_subst Laws.complex (fun env hc v h => ?_)
  simp only [rule4] at hc
  read_rule at hc
  exact Laws.complex.odd_pow hc h

theorem rule4_real_exponent_fractional_real : rule4_real_exponent.HoldsF .real := by
  refine rule4_subst Laws.real (fun env hc v h => ?_)
  simp only [rule4_real_exponent] at hc
  read_rule at hc
  exact pow_eq_square_real Interp.real.ext hc h

theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule65.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule65] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at hF ⊢
  obtain ⟨ω, hω⟩ := ratio_square_complex E (e := e) (m := m) (t := t) (hF.mono fun v hv => ⟨by simp only [hv], hv.2⟩)
  refine ⟨ω * 2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  rw [w2]
  generalize (PowerExt.complexWith E).pow (v ^ 2) ((m + 1) * 2⁻¹ + -1 * 1) = Y at *
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, ⟨?_, by field_simp⟩, ?_, by field_simp⟩
  · simp only [hv, w1, w3, v0, mul_eq_zero, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, and_self]
  · simp only [hv, w1, and_self]

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real := by
  refine ⟨by simp [Supported, rule65.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule65] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at hF ⊢
  obtain ⟨ω, hω⟩ := ratio_square_real E (e := e) (m := m) (t := t) (hF.mono fun v hv => by simp only [hv])
  refine ⟨ω * 2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  rw [w2]
  generalize (PowerExt.realWith E).pow (v ^ 2) ((m + 1) * 2⁻¹ + -1 * 1) = Y at *
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, ⟨?_, by field_simp⟩, ?_, by field_simp⟩
  · simp only [hv, w1, w3, v0, mul_eq_zero, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, and_self]
  · simp only [hv, w1, and_self]

end OSR.Rubi.S1_1_2_4
