module

public import OSR.Rubi.C1.S1_1_3_6.Stated
public import OSR.Rubi.C1.S1_1_3_6.Stated2
public import OSR.Rubi.C1.S1_1_3_6.Stated3
public import OSR.Rubi.C1.S1_1_3_6.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.ReciprocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.1.3.6: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`Laws.subst_local`).
-/

namespace OSR.Rubi.S1_1_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex := by
  refine holdsFX_subst_cut ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23.heads]) (fun E => ?_) fun E => ?_
  · refine cutThin_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact varies_moves _ hc (by decide) (.of_forall fun v => by simp [Dom])
  refine (Laws.complexWith E).subst_local _ (by decide) (fun ρ h => read_cutAway E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalF_cutAway, ((Laws.complexWith E).read _ _).1]
  simp only [rule23] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul] at hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at hc hF ⊢
  obtain ⟨ω, hω⟩ := ratio_recip_complex E (e := g) (d := 1) (m := m) (t := t)
    (hF.mono fun v hv => ⟨by simp only [hv], (one_mul (v⁻¹)).symm ▸ reciprocal_mem_slitPlane hv.2⟩)
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.complexWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.complexWith E).powDefined (g * v) m := by simp only [hv]
  have e0 : g ≠ 0 := left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.complexWith E).pow_add_two w1
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.complexWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  rw [w2, w5]
  generalize (PowerExt.complexWith E).pow v⁻¹ m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rule23_corrected_v2fractional_real : CRule.HoldsFX rule23_corrected.heads rule23_corrected .real := by
  refine ⟨by simp [Supported, rule23_corrected.heads], fun E _ => (Laws.realWith E).subst_local (fun _ => True) (by decide)
    (fun ρ h => ⟨((Laws.realWith E).read _ _).2.1 h, trivial⟩) (fun ρ => ((Laws.realWith E).read _ _).1) fun env hc t hF => ?_⟩
  simp only [rule23, rule23_corrected] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [one_mul, withExt_abs, withExt_abs_defined, true_and, and_true] at hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at hc hF ⊢
  obtain ⟨ω, hω⟩ := ratio_recip_real E (e := g) (d := 1) (m := m) (t := t) one_ne_zero (hF.mono fun v hv => by simp only [hv])
  simp only [one_mul] at hω
  refine ⟨-ω, fun v => -(v ^ 2)⁻¹, ?_⟩
  filter_upwards [hF, hω] with v hv ⟨v0, w1, w2⟩
  have w3 := (Laws.realWith E).alg.ne_zero _ _ w1
  have hu : (PowerExt.realWith E).powDefined (g * v) m := by simp only [hv]
  have e0 : g ≠ 0 := left_ne_zero_of_mul ((Laws.realWith E).pow.ne_zero _ _ hu)
  obtain ⟨w4, w5⟩ := (Laws.realWith E).pow_add_two w1
  rw [sq_abs] at w5
  obtain ⟨d0, f0⟩ := PowerIdentities.pow_recip_neg (.realWith E) (x := v) (n := n) (q := -1 * n) (by simp only [hv]) (by ring)
  rw [w2, w5]
  generalize (PowerExt.realWith E).pow |v⁻¹| m = Y at w3 ⊢
  have w6 : ¬Y * v⁻¹ ^ 2 = 0 := mul_ne_zero w3 (pow_ne_zero 2 (inv_ne_zero v0))
  refine ⟨⟨v0, hasStrictDerivAt_inv v0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 v0))⟩, ⟨⟨hu, v0, w1⟩, by field_simp⟩, ?_, ?_⟩
  · simp only [hv, d0, f0, w4, w6, not_false_eq_true, and_self, or_true]
  · rw [f0]
    field_simp

theorem rule1_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals rule1.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule1] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at hc hF ⊢
  obtain ⟨h1, ⟨-, j, hj⟩, n0⟩ := hc
  have hs : (m + 1) * n⁻¹ + -1 * 1 = ((j - 1 : ℤ) : 𝕜) := by push_cast; linear_combination hj
  have he : m = n * ((j - 1 : ℤ) : 𝕜) + (n - 1) := by
    push_cast; field_simp at hj; linear_combination hj
  refine ⟨P.pow g m * (n * P.pow b ((m + 1) * n⁻¹ + -1 * 1))⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨e1, -, e2⟩ := O.scale _ _ _ h1 (show P.powDefined (g * v) m by simp only [hv])
  have hn : P.powDefined v n := by simp only [hv]
  obtain ⟨u1, u2⟩ := L.alg.carry_pow L.pow (j - 1) hn hs he
  obtain ⟨k1, k2, k3⟩ := L.pow_add_scale ⟨j - 1, hs⟩ (show P.powDefined (b * P.pow v n) p by simp only [hv])
  have k4 := L.alg.ne_zero _ _ k1
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  simp only [add_assoc p]
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [e1, k1, n0, k4, mul_eq_zero, or_self, not_false_eq_true, or_true, and_self]
  · simp only [hv, k2, n0, not_false_eq_true, or_true, and_self]
  · rw [e2, u2, k3]
    generalize P.pow b ((m + 1) * n⁻¹ + -1 * 1) = K at *
    field_simp

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_subst Laws.real .real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_subst Laws.complex .complex

theorem rule9_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (G : I.ext.Gives ⟨"arith1", "gcd"⟩ Heads.gcdMeaning) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule9] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at hc hF ⊢
  obtain ⟨hn, hm, h0⟩ := hc
  obtain ⟨k, i, l, k0, g1, g2, hi1, hl⟩ := gcd_read G hm hn h0
  simp only [g1, g2, L.pow.pow_int]
  refine ⟨(k : 𝕜)⁻¹, fun v => k * (v ^ k * v⁻¹), ?_⟩
  filter_upwards [hF] with v hv
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ (show P.powDefined v m by simp only [hv])
  have y0 := zpow_ne_zero k v0
  obtain ⟨w1, w2⟩ := L.pow_carry_int k0 v0 hi1
  obtain ⟨a1, a2⟩ := L.pow_of_int_pow k0 v0 hl
  refine ⟨⟨by simp only [and_self, L.pow.int_defined _ _ v0], hasStrictDerivAt_zpow_near v0 k, mul_ne_zero k0 (mul_ne_zero y0 (inv_ne_zero v0))⟩, ?_, ?_, ?_⟩
  · simp only [k0, one_mul, not_false_eq_true, and_self]
  · simp only [hv, k0, w1, a1, a2, not_false_eq_true, or_true, and_self]
  · rw [w2]
    simp only [a2]
    field_simp

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.greatestCommonDivisor], fun E hE => rule9_subst (Laws.realWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule9.heads]) _ rfl)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.greatestCommonDivisor], fun E hE => rule9_subst (Laws.complexWith E)
    (hE Heads.greatestCommonDivisor (by simp [rule9.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_3_6
