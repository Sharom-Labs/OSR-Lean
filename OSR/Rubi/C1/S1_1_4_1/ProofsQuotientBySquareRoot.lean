module

public import OSR.Rubi.C1.S1_1_4_1.Stated
public import OSR.Toolkit.SquareRootSubstitution
public import OSR.Toolkit.LocalSubstitution
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ExponentialRules
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.4.1: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi.S1_1_4_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule9_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I)
    (O : NearLaws I P) :
    AntiderivSubstHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals rule9.substs := by
  refine L.subst_local (fun _ => True) (by decide) (fun ρ h => ⟨(L.read _ _).2.1 h, trivial⟩) (fun ρ => (L.read _ _).1)
    fun env hc t hF => ?_
  simp only [rule9] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b at hc hF ⊢
  obtain ⟨n2, b0⟩ := hc
  refine ⟨2 * (2 + -1 * n)⁻¹, fun v => b * P.pow v n * (2 + -1 * n) * 2⁻¹ * (I.root (a * v ^ 2 + b * P.pow v n) 2 ^ 3)⁻¹, ?_⟩
  have n0 : 2 + -1 * n ≠ 0 := fun h => n2 (by linear_combination -h)
  filter_upwards [hF] with v h
  obtain ⟨⟨h1, r⟩, r0⟩ := h
  have v0 := L.pow.ne_zero _ _ h1
  have T0 := L.alg.ne_zero _ _ h1
  have hp1 : ∀ {p : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => strict_pow L.pow (hasStrictDerivAt_id v) h
  have hD : HasStrictDerivAt (fun w => a * w ^ 2 + b * P.pow w n) (a * (2 * v) + b * (n * P.pow v n * 1 / v)) v :=
    ((((hasStrictDerivAt_id v).fun_pow 2).const_mul a).fun_add ((hp1 h1).const_mul b)).congr_deriv (by simp)
  have hd := (L.strict_over_sqrt Q (hasStrictDerivAt_id v) hD r r0).congr_deriv
    (g' := b * P.pow v n * (2 + -1 * n) * 2⁻¹ * (I.root (a * v ^ 2 + b * P.pow v n) 2 ^ 3)⁻¹)
    (by simp only [id]; field_simp; ring)
  have sq := Q.sq _ r
  have e : 1 + -1 * a * (v * (I.root (a * v ^ 2 + b * P.pow v n) 2)⁻¹) ^ 2 =
      b * P.pow v n * (I.root (a * v ^ 2 + b * P.pow v n) 2 ^ 2)⁻¹ := by
    generalize I.root (a * v ^ 2 + b * P.pow v n) 2 = R at sq r0 ⊢
    field_simp
    linear_combination sq
  rw [e]
  have k1 : b * P.pow v n * (I.root (a * v ^ 2 + b * P.pow v n) 2 ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero b0 T0) (inv_ne_zero (pow_ne_zero 2 r0))
  refine ⟨⟨⟨⟨h1, r⟩, r0⟩, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero b0 T0) n0) (by norm_num))
    (inv_ne_zero (pow_ne_zero 3 r0))⟩, ⟨n0, rfl⟩, k1, ?_⟩
  generalize 2 + -1 * n = N at n0 ⊢
  field_simp

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_subst Laws.real (.real _) NearLaws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_subst Laws.complex (.complex _) NearLaws.complex

end OSR.Rubi.S1_1_4_1
