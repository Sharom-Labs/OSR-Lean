import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsWithPrincipalValues
import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules007To012AndUnreleasedRule015
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.LinearCombinationRoots

/-!
# Rules with roots of constants, with principal values

Section 1.2.1.1, rules 7 and 12: `√(b² - 4 a c)` for every discriminant.  Rule 7 is the theorem of the library.  The proof of
rule 12 is the older one with a parameter `s`, `s² = b² - 4 a c`, in place of the root
(`holdsWithPrincipalValuesWithHeads_of_root_as_parameter`).
-/

noncomputable section

namespace OSR.Rubi


open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `b² - 4 a c` -/
private def disc : Expr := .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))

/-- Any discriminant, also a negative one: the theorem of the library. -/
example : rubi01_02_01_01Rule007OneOverQuadraticRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads
    rubi01_02_01_01Rule007OneOverQuadraticRewritingAnyCoefficients.heads .complex :=
  rubi01_02_01_01Rule007OneOverQuadraticRewritingAnyCoefficients_holds_with_principal_values

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients_parameter_holds [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients.withRootAsParameter disc "s").conditions (rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients.withRootAsParameter disc "s").body (rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients.withRootAsParameter disc "s").result (rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients.withRootAsParameter disc "s").integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, disc, CalculusRule.withRootAsParameter, CalculusRule.mapExpressions, Expr.replaceConstant, Condition.replaceConstant, List.map_cons, List.map_nil, reduceCtorEq, Expr.app2.injEq, Expr.pow.injEq, and_false, false_and, and_self, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "s" = s, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨Hs, ⟨k1, rfl⟩, H1, H2, H3, H4, -⟩ := hc
  have Hr : s ^ 2 = b ^ 2 + -1 * 4 * a * c := by rw [sq]; exact Hs
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ hF)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hq_1 : s ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [Hr]; ring
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) ((L.pow.ne_zero _ _ hF))
  have hn2 : b + 2 * c * x - s ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + s) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * s * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * s * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - s) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hz1 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + -1 * s * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x - s) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b * 2⁻¹ + -1 * s * 2⁻¹ + c * x = (b + 2 * c
          * x - s)
          * (2 : 𝕜) ^ (-1 : ℤ) by (field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn4 : b + 2 * c * x + s ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - s) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + s * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + s * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + s) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hp4 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + s * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x + s) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * 2⁻¹ + s * 2⁻¹ + c * x = (b + 2 * c
          * x + s)
          * (2 : 𝕜) ^ (-1 : ℤ) by (field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨hp2.1,
      (zpow_ne_zero k1 H3)⟩, ?_⟩
  have hq_2 : (4 * c) * (a + b * x + c * x ^ 2) = 1 * ((b + 2 * c * x - s) * (b + 2 * c * x + s)) := by
    linear_combination 1 * hq_1
  have hn6 : 4 * c ≠ 0 := by
    rw [show 4 * c = 4 * c by ring]
    exact mul_ne_zero (by norm_num) (H3)
  have hz3 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * c) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * c ^ k1 := by
    rw [show 4 * c = (2 : 𝕜) ^ (2 : ℤ) * c by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz3]
  have hz2 : (a + b * x + c * x ^ 2) ^ k1 = (b + 2 * c * x - s) ^ k1 * (b + 2 * c * x + s) ^ k1 * 1
      * (((2 : 𝕜) ^ k1) ^ 2 * c ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_2 hn6, hb1, one_zpow]
  rw [hz2]
  ring

/-- Any discriminant, also a negative one. -/
example :
    rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients.HoldsWithPrincipalValuesWithHeads rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients.heads .complex :=
  holdsWithPrincipalValuesWithHeads_of_root_as_parameter disc "s" (by decide)
    (fun _ _ _ => by simp [disc, HasValueOffCuts, Expr.closed, evalWithPowers])
    ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients.heads], fun E _ => rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients_parameter_holds (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
