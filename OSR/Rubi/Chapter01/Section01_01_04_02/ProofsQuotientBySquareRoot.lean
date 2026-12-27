module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules001To018
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.4.2: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution.conditions rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution.body rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution.result rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution.integrals rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n at hc hF ⊢
  obtain ⟨rfl, nj, b0⟩ := hc
  refine ⟨-2 * (n + -1 * j)⁻¹, fun v => P.pow v (j * 2⁻¹) * b * P.pow v n * (n + -1 * j) * (-2⁻¹) * v⁻¹ *
    (I.root (a * P.pow v j + b * P.pow v n) 2 ^ 3)⁻¹, ?_⟩
  have n0 : n + -1 * j ≠ 0 := fun h => nj (by linear_combination h)
  filter_upwards [hF] with v h
  obtain ⟨h0, ⟨⟨h1, h2⟩, r⟩, r0⟩ := h
  have v0 := L.pow.ne_zero _ _ h1
  have T0 := L.alg.ne_zero _ _ h2
  have h3 : P.powDefined v (j * 2⁻¹) := L.pow.defined_of_eq_add_int 1 h0 (by push_cast; ring)
  have X0 := L.alg.ne_zero _ _ h3
  have e1 : P.pow v (j * 2⁻¹ + -1 * 1) = P.pow v (j * 2⁻¹) * v⁻¹ := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := j * 2⁻¹) (-1) v0 (by push_cast; ring), zpow_neg_one]
  have e2 : P.pow v j = P.pow v (j * 2⁻¹) ^ 2 := by
    rw [sq, ← (L.alg.add _ _ _ h3 h3).2]; congr 1; ring
  have hp1 : ∀ {p : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h
  have hD : HasStrictDerivAt (fun w => a * P.pow w j + b * P.pow w n)
      (a * (j * P.pow v j * 1 / v) + b * (n * P.pow v n * 1 / v)) v :=
    ((hp1 h1).const_mul a).fun_add ((hp1 h2).const_mul b)
  have hd := (L.hasStrictDerivAt_div_root Q (hp1 h3) hD r r0).congr_deriv
    (g' := P.pow v (j * 2⁻¹) * b * P.pow v n * (n + -1 * j) * (-2⁻¹) * v⁻¹ *
      (I.root (a * P.pow v j + b * P.pow v n) 2 ^ 3)⁻¹)
    (by field_simp; ring)
  have sq := Q.sq _ r
  have e : 1 + -1 * a * (P.pow v (j * 2⁻¹) * (I.root (a * P.pow v j + b * P.pow v n) 2)⁻¹) ^ 2 =
      b * P.pow v n * (I.root (a * P.pow v j + b * P.pow v n) 2 ^ 2)⁻¹ := by
    generalize I.root (a * P.pow v j + b * P.pow v n) 2 = R at sq r0 ⊢
    rw [e2] at sq
    generalize P.pow v (j * 2⁻¹) = X at sq ⊢
    field_simp
    linear_combination sq
  rw [e, e1]
  have k1 : b * P.pow v n * (I.root (a * P.pow v j + b * P.pow v n) 2 ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero b0 T0) (inv_ne_zero (pow_ne_zero 2 r0))
  refine ⟨⟨⟨h3, ⟨⟨h1, h2⟩, r⟩, r0⟩, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero X0 b0) T0) n0)
    (by norm_num)) (inv_ne_zero v0) |> fun h => mul_ne_zero h (inv_ne_zero (pow_ne_zero 3 r0))⟩, ⟨n0, rfl⟩, k1, ?_⟩
  generalize n + -1 * j = N at n0 ⊢
  generalize P.pow v (j * 2⁻¹) = X at X0 ⊢
  field_simp

theorem rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_real : rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution.HoldsForAllExponents .real := rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_of_laws InterpretationLaws.real (.real _) InterpretationLawsNearPoint.real

theorem rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_complex : rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_02Rule017XPowerOverSqrtOfXPowerSumSubstitution_holds_of_laws InterpretationLaws.complex (.complex _) InterpretationLawsNearPoint.complex

end OSR.Rubi
