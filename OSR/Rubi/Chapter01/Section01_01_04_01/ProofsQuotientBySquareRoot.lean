module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_01.StatedRules001To015
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.4.1: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution.conditions rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution.body rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution.result rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution.integrals rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution] at hc hF ⊢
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
    fun h => hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h
  have hD : HasStrictDerivAt (fun w => a * w ^ 2 + b * P.pow w n) (a * (2 * v) + b * (n * P.pow v n * 1 / v)) v :=
    ((((hasStrictDerivAt_id v).fun_pow 2).const_mul a).fun_add ((hp1 h1).const_mul b)).congr_deriv (by simp)
  have hd := (L.hasStrictDerivAt_div_root Q (hasStrictDerivAt_id v) hD r r0).congr_deriv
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

theorem rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_real : rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution.HoldsForAllExponents .real := rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_of_laws InterpretationLaws.real (.real _) InterpretationLawsNearPoint.real

theorem rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_complex : rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule009OneOverSqrtOfXPowerSumSubstitution_holds_of_laws InterpretationLaws.complex (.complex _) InterpretationLawsNearPoint.complex

end OSR.Rubi
