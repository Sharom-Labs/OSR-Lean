module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_08.StatedRules001To017
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FlatSubstitution
import OSR.Toolkit.QuotientBySquareRootAlgebra
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.2.8: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution.conditions rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution.body rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution.result rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution.integrals rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution.substs := by
  refine L.substitution_holds_allowing_zero_derivative (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  obtain ⟨h1, h2, h3, A0, d0, e0, c0⟩ := hc
  have hN := hF.self_of_nhds
  obtain ⟨r, h0⟩ := hN
  have r0 := right_ne_zero_of_mul h0
  have x0 := left_ne_zero_of_mul h0
  have sq := Q.sq _ r
  have D0 : a + b * t ^ 2 + c * t ^ 4 ≠ 0 := sq ▸ pow_ne_zero 2 r0
  obtain ⟨H0, E⟩ := even_quartic_quotient A0 c0 d0 e0 h1 h2 h3 D0 x0
  have hD : HasStrictDerivAt (fun w => a + b * w ^ 2 + c * w ^ 4) (2 * b * t + 4 * c * t ^ 3) t :=
    ((((hasStrictDerivAt_id t).fun_pow 2).const_mul b).const_add a |>.fun_add (((hasStrictDerivAt_id t).fun_pow 4).const_mul c)).congr_deriv
      (by simp; ring)
  have hN : HasStrictDerivAt (fun w => (A + B * w) ^ 2) (2 * (A + B * t) * B) t :=
    (((hasStrictDerivAt_id t).const_mul B).const_add A |>.fun_pow 2).congr_deriv (by simp)
  have hd := (L.hasStrictDerivAt_div_root Q hN hD r r0).hasDerivAt
  have e1 : 6 * A ^ 3 * B * d + 3 * A ^ 4 * e + -1 * a * e * ((A + B * t) ^ 2 * (I.root (a + b * t ^ 2 + c * t ^ 4) 2)⁻¹) ^ 2 =
        ((6 * A ^ 3 * B * d + 3 * A ^ 4 * e) * (a + b * t ^ 2 + c * t ^ 4) - a * e * (A + B * t) ^ 4) *
          (I.root (a + b * t ^ 2 + c * t ^ 4) 2 ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow, sq]; generalize a + b * t ^ 2 + c * t ^ 4 = D at D0 ⊢; field_simp; ring
  refine ⟨-1 * A ^ 2 * (B * d + A * e) * e⁻¹, _, ?_, hd, ?_, ?_⟩
  · filter_upwards [hF] with v ⟨r, h0⟩
    exact ⟨⟨r, right_ne_zero_of_mul h0⟩, e0, rfl⟩
  · have hc : ContinuousAt (fun u => 6 * A ^ 3 * B * d + 3 * A ^ 4 * e + -1 * a * e * u ^ 2)
        ((A + B * t) ^ 2 * (I.root (a + b * t ^ 2 + c * t ^ 4) 2)⁻¹) := by fun_prop
    exact hc.eventually_ne (by rw [e1]; exact mul_ne_zero H0 (inv_ne_zero (pow_ne_zero 2 r0)))
  · rw [e1]
    generalize (6 * A ^ 3 * B * d + 3 * A ^ 4 * e) * (a + b * t ^ 2 + c * t ^ 4) - a * e * (A + B * t) ^ 4 = H at H0 E ⊢
    generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = R at r0 ⊢
    generalize a + b * t ^ 2 + c * t ^ 4 = D at E ⊢
    generalize -1 * A ^ 2 * (B * d + A * e) = C at E ⊢
    generalize d + e * t = X at x0 E ⊢
    field_simp
    linear_combination -2 * E

theorem rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution_holds_real : rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution_holds_of_laws InterpretationLaws.real (.real _)

theorem rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution_holds_complex : rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_08Rule017LinearOverProductOfLinearAndSqrtQuarticTrinomialSubstitution_holds_of_laws InterpretationLaws.complex (.complex _)

end OSR.Rubi
