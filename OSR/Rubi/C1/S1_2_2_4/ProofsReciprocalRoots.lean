module

public import OSR.Rubi.C1.S1_2_2_4.StatedReciprocalRoots
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.2.4: roots under one

Rules with `y = 1/(b x)^(1/k)`, by `antiderivSubstHoldsF_reciprocal_root`.
-/

namespace OSR.Rubi.S1_2_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule23_corrected_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P)
    (_ : PowerIdentities I P) (_ : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule23_corrected.x rule23_corrected.conditions rule23_corrected.body rule23_corrected.result rule23_corrected.integrals rule23_corrected.substs := by
  refine antiderivSubstHoldsF_root O.pow O.alg D (.inr (.inl ⟨"f", by decide, by decide,
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl))
  exact .mul_right (.mul_right (.root_pow O.pow r) (.pow (.app2 _ (.var rfl) (.root_lit' O.pow r h0)) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.root_lit' O.pow r h0)) (.root_lit' O.pow r h0)) (.var rfl) (by decide))

theorem rule23_corrected_v2fractional_real : CRule.HoldsFX rule23_corrected.heads rule23_corrected .real :=
  ⟨by simp [Supported, rule23_corrected.heads, Heads.denominator], fun E hE => rule23_corrected_substF (NearLaws.realWith E)
    (PowerIdentities.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule23_corrected.heads]) _ rfl)⟩

theorem rule23_corrected_v2fractional_complex : CRule.HoldsFX rule23_corrected.heads rule23_corrected .complex :=
  ⟨by simp [Supported, rule23_corrected.heads, Heads.denominator], fun E hE => rule23_corrected_substF (NearLaws.complexWith E)
    (PowerIdentities.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule23_corrected.heads]) _ rfl)⟩

theorem rule24_corrected_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P)
    (_ : PowerIdentities I P) (_ : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule24_corrected.x rule24_corrected.conditions rule24_corrected.body rule24_corrected.result rule24_corrected.integrals rule24_corrected.substs := by
  refine antiderivSubstHoldsF_root O.pow O.alg D (.inr (.inl ⟨"f", by decide, by decide,
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl))
  exact .mul_right (.mul_right (.root_pow O.pow r) (.pow (.app2 _ (.var rfl) (.root_lit' O.pow r h0)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.root_lit' O.pow r h0)) (.var rfl) (by decide))

theorem rule24_corrected_v2fractional_real : CRule.HoldsFX rule24_corrected.heads rule24_corrected .real :=
  ⟨by simp [Supported, rule24_corrected.heads, Heads.denominator], fun E hE => rule24_corrected_substF (NearLaws.realWith E)
    (PowerIdentities.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule24_corrected.heads]) _ rfl)⟩

theorem rule24_corrected_v2fractional_complex : CRule.HoldsFX rule24_corrected.heads rule24_corrected .complex :=
  ⟨by simp [Supported, rule24_corrected.heads, Heads.denominator], fun E hE => rule24_corrected_substF (NearLaws.complexWith E)
    (PowerIdentities.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule24_corrected.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_2_4
