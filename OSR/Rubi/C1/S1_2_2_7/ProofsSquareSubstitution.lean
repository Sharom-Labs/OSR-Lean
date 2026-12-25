module

public import OSR.Rubi.C1.S1_2_2_7.Stated3
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.FlatSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.2.7: substitution of the square

Rules with `y = x^2`.
-/

namespace OSR.Rubi.S1_2_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule31_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) :
    AntiderivSubstHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals rule31.substs := by
  refine L.subst_flat (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule31] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  have hf : Heads.IsPoly { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] } := (hP _ _).1 hc.2
  have hall : ∀ u, I.ext.fnDefined "Px" [u] := fun u => (hf.choose_spec u).1
  have h0 := hF.self_of_nhds
  have hsq : P.pow t 2 = t ^ 2 := by simpa using L.pow.pow_int t 2
  have h1 : P.powDefined (d + e * t ^ 2) q := by simp only [h0]
  have h2 : P.powDefined (a + b * t ^ 2 + c * t ^ 4) p := by simp only [h0]
  have e4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [e4] at h2 ⊢
  have c1 : ContinuousAt (fun u => d + e * u) (t ^ 2) := by fun_prop
  have c2 : ContinuousAt (fun u => a + b * u + c * u ^ 2) (t ^ 2) := by fun_prop
  refine ⟨1 * 2⁻¹, 2 * t, .of_forall fun _ => rfl, by simpa using hasDerivAt_pow 2 t, ?_, ?_⟩
  · filter_upwards [c1.eventually (L.pow.defined_nhds _ _ h1), c2.eventually (L.pow.defined_nhds _ _ h2)] with u h3 h4
    exact ⟨⟨hall u, h3⟩, h4⟩
  · rw [hsq]; ring

theorem rule31_v2fractional_real : CRule.HoldsFX rule31.heads rule31 .real :=
  ⟨by simp [Supported, rule31.heads, Heads.polyQ], fun E hE => rule31_subst (Laws.realWith E) (hE Heads.polyQ (by simp [rule31.heads]) _ rfl)⟩

theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex :=
  ⟨by simp [Supported, rule31.heads, Heads.polyQ], fun E hE => rule31_subst (Laws.complexWith E) (hE Heads.polyQ (by simp [rule31.heads]) _ rfl)⟩

theorem rule32_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) :
    AntiderivSubstHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals rule32.substs := by
  refine L.subst_flat (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule32] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at hc hF ⊢
  have hf : Heads.IsPoly { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] } := (hP _ _).1 hc.2
  have hall : ∀ u, I.ext.fnDefined "Px" [u] := fun u => (hf.choose_spec u).1
  have h0 := hF.self_of_nhds
  have hsq : P.pow t 2 = t ^ 2 := by simpa using L.pow.pow_int t 2
  have h1 : P.powDefined (d + e * t ^ 2) q := by simp only [h0]
  have h2 : P.powDefined (a + c * t ^ 4) p := by simp only [h0]
  have e4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [e4] at h2 ⊢
  have c1 : ContinuousAt (fun u => d + e * u) (t ^ 2) := by fun_prop
  have c2 : ContinuousAt (fun u => a + c * u ^ 2) (t ^ 2) := by fun_prop
  refine ⟨1 * 2⁻¹, 2 * t, .of_forall fun _ => rfl, by simpa using hasDerivAt_pow 2 t, ?_, ?_⟩
  · filter_upwards [c1.eventually (L.pow.defined_nhds _ _ h1), c2.eventually (L.pow.defined_nhds _ _ h2)] with u h3 h4
    exact ⟨⟨hall u, h3⟩, h4⟩
  · rw [hsq]; ring

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads, Heads.polyQ], fun E hE => rule32_subst (Laws.realWith E) (hE Heads.polyQ (by simp [rule32.heads]) _ rfl)⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads, Heads.polyQ], fun E hE => rule32_subst (Laws.complexWith E) (hE Heads.polyQ (by simp [rule32.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_2_7
