module

public import OSR.Rubi.C1.S1_2_3_4.Stated2
public import OSR.Rubi.C1.S1_2_3_4.StatedReciprocalRoots
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.ReciprocalRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.3.4: roots under one

Rules with `y = 1/(b x)^(1/k)`, by `antiderivSubstHoldsF_reciprocal_root`.
-/

namespace OSR.Rubi.S1_2_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule77_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P)
    (J : PowerIdentities I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule77.x rule77.conditions rule77.body rule77.result rule77.integrals rule77.substs := by
  refine antiderivSubstHoldsF_reciprocal_root O.pow O.alg D
    (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hn := integer_or_positive (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hj := hc _ (List.mem_of_getElem? (i := 1) rfl)
  exact OSR.Toolkit.Carry.insert (.swap' (OSR.Toolkit.Carry.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (OSR.Toolkit.Agree.reciprocal_root O J L r h0 hn (minus_one_times rfl) (minus_denominator_times r _))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (OSR.Toolkit.Agree.reciprocal_root O J L r h0 hn (minus_one_times rfl) (minus_denominator_times r _))) (OSR.Toolkit.Agree.reciprocal_root O J L r h0 (double_or_positive hj hn) (minus_two_times hj rfl) (minus_two_denominators_times r _ hj))) (.var rfl) (by decide))

theorem rule77_v2fractional_real : CRule.HoldsFX rule77.heads rule77 .real :=
  ⟨by simp [Supported, rule77.heads, Heads.denominator], fun E hE => rule77_substF (NearLaws.realWith E)
    (PowerIdentities.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule77.heads]) _ rfl)⟩

theorem rule77_v2fractional_complex : CRule.HoldsFX rule77.heads rule77 .complex :=
  ⟨by simp [Supported, rule77.heads, Heads.denominator], fun E hE => rule77_substF (NearLaws.complexWith E)
    (PowerIdentities.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule77.heads]) _ rfl)⟩

theorem rule78_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P)
    (J : PowerIdentities I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule78.x rule78.conditions rule78.body rule78.result rule78.integrals rule78.substs := by
  refine antiderivSubstHoldsF_reciprocal_root O.pow O.alg D
    (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r => ?_
  have h0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hn := integer_or_positive (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hj := hc _ (List.mem_of_getElem? (i := 1) rfl)
  exact OSR.Toolkit.Carry.insert (.swap' (OSR.Toolkit.Carry.reciprocal_root O.pow r) (.pow (.app2 _ (.var rfl) (OSR.Toolkit.Agree.reciprocal_root O J L r h0 hn (minus_one_times rfl) (minus_denominator_times r _))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (OSR.Toolkit.Agree.reciprocal_root O J L r h0 (double_or_positive hj hn) (minus_two_times hj rfl) (minus_two_denominators_times r _ hj))) (.var rfl) (by decide))

theorem rule78_v2fractional_real : CRule.HoldsFX rule78.heads rule78 .real :=
  ⟨by simp [Supported, rule78.heads, Heads.denominator], fun E hE => rule78_substF (NearLaws.realWith E)
    (PowerIdentities.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule78.heads]) _ rfl)⟩

theorem rule78_v2fractional_complex : CRule.HoldsFX rule78.heads rule78 .complex :=
  ⟨by simp [Supported, rule78.heads, Heads.denominator], fun E hE => rule78_substF (NearLaws.complexWith E)
    (PowerIdentities.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule78.heads]) _ rfl)⟩

theorem rule26_corrected_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P)
    (_ : PowerIdentities I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule26_corrected.x rule26_corrected.conditions rule26_corrected.body rule26_corrected.result rule26_corrected.integrals rule26_corrected.substs := by
  refine antiderivSubstHoldsF_root O.pow O.alg D (.inr (.inl ⟨"f", by decide, by decide,
    fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 1) rfl)).2) fun env hc q v y w r => ?_
  have h0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hn := integer_or_positive (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hj := hc _ (List.mem_of_getElem? (i := 0) rfl)
  exact .mul_right (.mul_right (.root_pow O.pow r) (.pow (.app2 _ (.var rfl) (OSR.Toolkit.Agree.root_positive_power O L r h0 hn ⟨trivial, rfl⟩ r.times)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (OSR.Toolkit.Agree.root_positive_power O L r h0 (double_or_positive hj hn) (two_times hj rfl) (r.times_two hj))) (.var rfl) (by decide))

theorem rule26_corrected_v2fractional_real : CRule.HoldsFX rule26_corrected.heads rule26_corrected .real :=
  ⟨by simp [Supported, rule26_corrected.heads, Heads.denominator], fun E hE => rule26_corrected_substF (NearLaws.realWith E)
    (PowerIdentities.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule26_corrected.heads]) _ rfl)⟩

theorem rule26_corrected_v2fractional_complex : CRule.HoldsFX rule26_corrected.heads rule26_corrected .complex :=
  ⟨by simp [Supported, rule26_corrected.heads, Heads.denominator], fun E hE => rule26_corrected_substF (NearLaws.complexWith E)
    (PowerIdentities.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule26_corrected.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_3_4
