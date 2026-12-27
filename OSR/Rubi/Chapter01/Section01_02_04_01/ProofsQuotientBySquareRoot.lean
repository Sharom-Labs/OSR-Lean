module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_01.StatedRules002To010AndVersion4_16Rule001
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.4.1: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution.conditions rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution.body rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution.result rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution.integrals rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "r" = r at hc hF ⊢
  obtain ⟨rfl, n2, D0⟩ := hc
  refine ⟨-2 * (n + -1 * 2)⁻¹, fun v => v * P.pow v (n + -1 * 2) ^ 2 * (b ^ 2 + -1 * 4 * a * c) * (n + -1 * 2) * 2⁻¹ * v ^ 2 * v⁻¹ * (I.root (a * v ^ 2 + b * P.pow v n + c * P.pow v (2 * n + -1 * 2)) 2 ^ 3)⁻¹, ?_⟩
  have n0 : n + -1 * 2 ≠ 0 := fun h => n2 (by linear_combination h)
  filter_upwards [hF] with v h
  obtain ⟨⟨⟨h2, h3⟩, r⟩, r0⟩ := h
  have v0 := L.pow.ne_zero _ _ h2
  have X0 := v0
  have hW : P.powDefined v (n + -1 * 2) := L.pow.defined_of_eq_add_int (-2) h2 (by push_cast; ring)
  have e2 : P.pow v n = v ^ 2 * P.pow v (n + -1 * 2) := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := n + -1 * 2) 2 v0 (by push_cast; ring)]; norm_cast; ring
  have e3 : P.pow v (2 * n + -1 * 2) = v ^ 2 * P.pow v (n + -1 * 2) ^ 2 := by
    rw [show 2 * n + -1 * 2 = n + (n + -1 * 2) by ring, (L.alg.add _ _ _ h2 hW).2, e2]; ring
  have W0 := L.alg.ne_zero _ _ hW
  have hp1 : ∀ {p : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h
  have hD : HasStrictDerivAt (fun w => a * w ^ 2 + b * P.pow w n + c * P.pow w (2 * n + -1 * 2))
      (a * (2 * v) + b * (n * P.pow v n * 1 / v) + c * ((2 * n + -1 * 2) * P.pow v (2 * n + -1 * 2) * 1 / v)) v :=
    (((((hasStrictDerivAt_id v).fun_pow 2).const_mul a).fun_add ((hp1 h2).const_mul b)).fun_add ((hp1 h3).const_mul c)).congr_deriv (by simp)
  have hN : HasStrictDerivAt (fun w => w * (2 * a + b * P.pow w (n + -1 * 2)))
      (1 * (2 * a + b * P.pow v (n + -1 * 2)) + v * (b * ((n + -1 * 2) * P.pow v (n + -1 * 2) * 1 / v))) v :=
    ((hasStrictDerivAt_id v).fun_mul (((hp1 hW).const_mul b).const_add (2 * a)))
  have sq := Q.sq _ r
  have hd := (L.hasStrictDerivAt_div_root Q hN hD r r0).congr_deriv (g' := v * P.pow v (n + -1 * 2) ^ 2 * (b ^ 2 + -1 * 4 * a * c) * (n + -1 * 2) * 2⁻¹ * v ^ 2 * v⁻¹ * (I.root (a * v ^ 2 + b * P.pow v n + c * P.pow v (2 * n + -1 * 2)) 2 ^ 3)⁻¹) (by
    rw [e3, e2]
    generalize P.pow v (n + -1 * 2) = W at W0 ⊢; field_simp; ring)
  have e : 4 * a + -1 * (v * (2 * a + b * P.pow v (n + -1 * 2)) * (I.root (a * v ^ 2 + b * P.pow v n + c * P.pow v (2 * n + -1 * 2)) 2)⁻¹) ^ 2 =
      -(b ^ 2 + -1 * 4 * a * c) * v ^ 2 * P.pow v (n + -1 * 2) ^ 2 * (I.root (a * v ^ 2 + b * P.pow v n + c * P.pow v (2 * n + -1 * 2)) 2 ^ 2)⁻¹ := by
    generalize I.root (a * v ^ 2 + b * P.pow v n + c * P.pow v (2 * n + -1 * 2)) 2 = R at sq r0 ⊢
    rw [e3, e2] at sq
    generalize P.pow v (n + -1 * 2) = W at sq ⊢
    field_simp
    linear_combination 4 * a * sq
  have k1 : -(b ^ 2 + -1 * 4 * a * c) * v ^ 2 * P.pow v (n + -1 * 2) ^ 2 * (I.root (a * v ^ 2 + b * P.pow v n + c * P.pow v (2 * n + -1 * 2)) 2 ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 D0) (pow_ne_zero 2 X0)) (pow_ne_zero 2 W0)) (inv_ne_zero (pow_ne_zero 2 r0))
  have k2 : v * P.pow v (n + -1 * 2) ^ 2 * (b ^ 2 + -1 * 4 * a * c) * (n + -1 * 2) * 2⁻¹ * v ^ 2 * v⁻¹ * (I.root (a * v ^ 2 + b * P.pow v n + c * P.pow v (2 * n + -1 * 2)) 2 ^ 3)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero X0 (pow_ne_zero 2 W0)) D0) n0)
      (by norm_num)) (pow_ne_zero 2 X0)) (inv_ne_zero v0)) (inv_ne_zero (pow_ne_zero 3 r0))
  rw [e]
  refine ⟨⟨⟨hW, ⟨⟨h2, h3⟩, r⟩, r0⟩, hd, k2⟩, ⟨n0, rfl⟩, k1, ?_⟩
  generalize n + -1 * 2 = N at W0 n0 ⊢
  generalize b ^ 2 + -1 * 4 * a * c = Δ at D0 ⊢
  generalize P.pow v N = W at W0 ⊢
  field_simp

theorem rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution_holds_real : rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution.HoldsForAllExponents .real := rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution_holds_of_laws InterpretationLaws.real (.real _) InterpretationLawsNearPoint.real

theorem rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution_holds_complex : rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_01Rule004OneOverSqrtOfXPowerSumSubstitution_holds_of_laws InterpretationLaws.complex (.complex _) InterpretationLawsNearPoint.complex

end OSR.Rubi
