module

public import OSR.Rubi.C1.S1_2_3_6.Stated3
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.ReciprocalRootPolynomial
import OSR.Toolkit.ReciprocalRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.3.6: roots under one, with a polynomial

The rule with `y = 1/(b x)^(1/k)` and a polynomial factor, by `antiderivSubstHoldsF_reciprocal_root`.
-/

namespace OSR.Rubi.S1_2_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule16_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (O : NearLaws I P)
    (J : PowerIdentities I P) (L : PowerRoot P) (D : ReadsDenominator I)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning) (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P rule16.x rule16.conditions rule16.body rule16.result rule16.integrals rule16.substs := by
  refine antiderivSubstHoldsF_reciprocal_root O.pow O.alg D
    (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl))) (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 1) rfl)).2) fun env hc q v y w r => ?_
  have h0 := ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hn := integer_or_positive (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have hj := hc _ (List.mem_of_getElem? (i := 2) rfl)
  exact OSR.Toolkit.Carry.insert (OSR.Toolkit.Carry.reciprocal_root_polynomial O.pow hP hX (hc _ (List.mem_of_getElem? (i := 0) rfl))
    (hc _ (List.mem_of_getElem? (i := 5) rfl)) r h0)
    (.pow (.app2 _ (.app2 _ (.var rfl) (OSR.Toolkit.Agree.reciprocal_root O J L r h0 hn (minus_one_times rfl) (minus_denominator_times r _)))
      (OSR.Toolkit.Agree.reciprocal_root O J L r h0 (double_or_positive hj hn) (minus_two_times hj rfl)
        (minus_two_denominators_times r _ hj))) (.var rfl) (by decide))

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads, Heads.denominator, Heads.polyQ, Heads.exponent], fun E hE => rule16_substF (NearLaws.realWith E)
    (PowerIdentities.realWith E) (PowerRoot.realWith E) (hE Heads.denominator (by simp [rule16.heads]) _ rfl)
    (hE Heads.polyQ (by simp [rule16.heads]) _ rfl) (hE Heads.exponent (by simp [rule16.heads]) _ rfl)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads, Heads.denominator, Heads.polyQ, Heads.exponent], fun E hE => rule16_substF (NearLaws.complexWith E)
    (PowerIdentities.complexWith E) (PowerRoot.complexWith E) (hE Heads.denominator (by simp [rule16.heads]) _ rfl)
    (hE Heads.polyQ (by simp [rule16.heads]) _ rfl) (hE Heads.exponent (by simp [rule16.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_3_6
