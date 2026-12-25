module

public import OSR.Rubi.C1.S1_1_3_6.Stated2
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.ReciprocalRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.3.6: roots under one

Rules with `y = 1/(b x)^(1/k)`, by `antiderivSubstHoldsF_reciprocal_root`.
-/

namespace OSR.Rubi.S1_1_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule22_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P)
    (J : PowerIdentities I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule22.x rule22.conditions rule22.body rule22.result rule22.integrals rule22.substs := by
  refine antiderivSubstHoldsF_reciprocal_root O.pow O.alg D
    (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hn := integer_or_positive (hc _ (List.mem_of_getElem? (i := 2) rfl))
  exact OSR.Toolkit.Carry.insert (OSR.Toolkit.Carry.insert (.swap' (OSR.Toolkit.Carry.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (OSR.Toolkit.Agree.reciprocal_root O J L r h0 hn (minus_one_times rfl) (minus_denominator_times r _))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (OSR.Toolkit.Agree.reciprocal_root O J L r h0 hn (minus_one_times rfl) (minus_denominator_times r _))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (OSR.Toolkit.Agree.reciprocal_root O J L r h0 hn (minus_one_times rfl) (minus_denominator_times r _))) (.var rfl) (by decide))

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads, Heads.denominator], fun E hE => rule22_substF (NearLaws.realWith E)
    (PowerIdentities.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule22.heads]) _ rfl)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads, Heads.denominator], fun E hE => rule22_substF (NearLaws.complexWith E)
    (PowerIdentities.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule22.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_3_6
