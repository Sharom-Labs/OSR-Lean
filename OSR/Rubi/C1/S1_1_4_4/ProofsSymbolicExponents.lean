module

public import OSR.Rubi.C1.S1_1_4_4.Stated2
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.1.4.4: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_1_4_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (G : I.ext.Gives ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    AntiderivSubstHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals rule5.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule5] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at hc hF ⊢
  obtain ⟨hn, hm, h0, hi⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, hl⟩ := gcd_read G hm hn h0
  obtain ⟨-, i2, hi2⟩ := hi
  rw [g2] at hi2
  have hi : j = k * i2 := by rw [← hi2]; field_simp
  have k1 : P.pow (k : 𝕜) (-1) = (k : 𝕜)⁻¹ := L.pow.pow_neg_one _
  have k2 : P.powDefined (k : 𝕜) (-1) := by simpa using L.pow.int_defined _ (-1) k0
  simp only [g1, g2, L.pow.pow_int, k1, k2]
  refine ⟨(k : 𝕜)⁻¹, fun v => k * (v ^ k * v⁻¹), ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ (show P.powDefined v m by simp only [hv])
  have y0 := zpow_ne_zero k v0
  obtain ⟨w1, w2⟩ := L.pow_carry_int k0 v0 hi1
  obtain ⟨a1, a2⟩ := L.pow_of_int_pow k0 v0 hl
  obtain ⟨d1, d2⟩ := L.pow_of_int_pow k0 v0 hi
  refine ⟨⟨by simp only [and_self, L.pow.int_defined _ _ v0], hasStrictDerivAt_zpow_near v0 k, mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero v0))⟩, ?_, ?_, ?_⟩
  · simp only [k0, one_mul, not_false_eq_true, and_self]
  · simp only [hv, k0, w1, a1, d1, a2, d2, not_false_eq_true, or_true, and_self]
  · rw [w2]
    simp only [a2, d2]
    field_simp

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.greatestCommonDivisor], fun E hE => rule5_subst (Laws.realWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule5.heads]) _ rfl)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.greatestCommonDivisor], fun E hE => rule5_subst (Laws.complexWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule5.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_4_4
