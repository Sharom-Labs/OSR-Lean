module

public import OSR.Rubi.C1.S1_2_1_5.Stated
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientBySquareRootAlgebra
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.1.5: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi.S1_2_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule39_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I) :
    AntiderivSubstHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals rule39.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule39] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨hb, s0, d0, e0, hs⟩ := hc
  replace hs := hs.2
  rw [show P.pow e 2 = e ^ 2 by simpa using L.pow.pow_int e 2] at hs
  have hs2 := Q.sq _ hs
  have S0 : I.root (e ^ 2 + -1 * 4 * d * f) 2 ≠ 0 := fun h => s0 (by rw [← hs2, h]; simp)
  have d2 : 2 * d ≠ 0 := mul_ne_zero two_ne_zero d0
  generalize I.root (e ^ 2 + -1 * 4 * d * f) 2 = s at hs2 S0 ⊢
  refine ⟨-2 * e, fun v => s * 2⁻¹ * (1 + (e + s) * v * (2 * d)⁻¹) * (I.root (d + e * v + f * v ^ 2) 2 ^ 3)⁻¹, ?_⟩
  filter_upwards [hF] with v ⟨r, h0⟩
  have r0 := right_ne_zero_of_mul h0
  have x0 := left_ne_zero_of_mul h0
  have sq := Q.sq _ r
  obtain ⟨N0, k1, k2, k3⟩ := quadratic_quotient (c := c) d0 hs2 hb sq r0
  have hD : HasStrictDerivAt (fun w => d + e * w + f * w ^ 2) (e + 2 * f * v) v :=
    ((((hasStrictDerivAt_id v).const_mul e).const_add d).fun_add (((hasStrictDerivAt_id v).fun_pow 2).const_mul f)).congr_deriv (by simp; ring)
  have hN : HasStrictDerivAt (fun w => 1 + (e + s) * w * (2 * d)⁻¹) ((e + s) * (2 * d)⁻¹) v :=
    ((((hasStrictDerivAt_id v).const_mul (e + s)).mul_const (2 * d)⁻¹).const_add 1).congr_deriv (by simp)
  have hd := L.strict_over_sqrt Q hN hD r r0
  rw [k1] at hd
  rw [k2, k3]
  have k4 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e0 (pow_ne_zero 2 S0)) (pow_ne_zero 2 N0)) x0) (inv_ne_zero (pow_ne_zero 4 r0))
  refine ⟨⟨⟨⟨hs, d2⟩, r, r0⟩, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero S0 (by norm_num)) N0) (inv_ne_zero (pow_ne_zero 3 r0))⟩, rfl, k4, ?_⟩
  generalize 1 + (e + s) * v * (2 * d)⁻¹ = N at N0 ⊢
  generalize a + b * v + c * v ^ 2 = X at x0 ⊢
  generalize I.root (d + e * v + f * v ^ 2) 2 = R at r0 ⊢
  field_simp

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ => rule39_subst (Laws.realWith E) (.real E)⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads], fun E _ => rule39_subst (Laws.complexWith E) (.complex E)⟩

end OSR.Rubi.S1_2_1_5
