module

public import OSR.Rubi.C1.S1_2_2_6.Stated2
public import OSR.Rubi.C1.S1_2_2_6.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.2.6: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_2_2_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {cs : List Cond}
    (hs : ∀ env : String → 𝕜, Conds I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    : AntiderivSubstHoldsF I P "x" cs rule2.body rule2.result rule2.integrals rule2.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  simp only [rule2] at hF ⊢
  read_rule at hF ⊢
  have hsq : ∀ v, P.pow v 2 = v ^ 2 := fun v => by simpa using L.pow.pow_int v 2
  simp only [hsq] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hm hF ⊢
  refine ⟨2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, by simp, ?_, ?_⟩
  · simp only [hv, h4, h1, and_self]
  · rw [h2, h4]
    field_simp

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real := by
  refine ⟨by simp [Supported, rule2.heads], fun E _ => rule2_subst (Laws.realWith E) (fun env hc v h => ?_)⟩
  simp only [rule2] at hc
  read_rule at hc
  exact (Laws.realWith E).odd_pow hc h

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex := by
  refine ⟨by simp [Supported, rule2.heads], fun E _ => rule2_subst (Laws.complexWith E) (fun env hc v h => ?_)⟩
  simp only [rule2] at hc
  read_rule at hc
  exact (Laws.complexWith E).odd_pow hc h

theorem rule2_real_exponent_v2fractional_real : CRule.HoldsFX rule2_real_exponent.heads rule2_real_exponent .real := by
  refine ⟨by simp [Supported, rule2_real_exponent.heads], fun E _ => rule2_subst (Laws.realWith E) (fun env hc v h => ?_)⟩
  simp only [rule2_real_exponent] at hc
  read_rule at hc
  exact pow_eq_square_real E hc h

end OSR.Rubi.S1_2_2_6
