module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules048To064
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi09_03Rule064FunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule064FunctionUnevaluated.heads rubi09_03Rule064FunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule064FunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi09_03Rule064FunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule064FunctionUnevaluated.heads rubi09_03Rule064FunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule064FunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_03Rule048FunctionTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule048FunctionTimesTrinomialPowerRewriting.conditions rubi09_03Rule048FunctionTimesTrinomialPowerRewriting.body rubi09_03Rule048FunctionTimesTrinomialPowerRewriting.result rubi09_03Rule048FunctionTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_03Rule048FunctionTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H3)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := 4) (e := (k1 : 𝕜)) (r := ((2 : 𝕜) ^ k1) ^ 2) k1 (by norm_num)
      (by ring) (by
      rw [show 4 = (2 : 𝕜) ^ (2 : ℤ) by ring, ← zpow_mul (2 : 𝕜), show (2 : ℤ) * k1 = 2 * k1 by ring, hz1])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2] at H8 ⊢
  have hn2 : 2 * P.pow x n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c * P.pow x n ^ 2 = (2 * P.pow x n
        * c + b) * ((2 * P.pow x n * c + b) / (4
        * c)) by (generalize P.pow x n = X1 at *; field_simp; ring), h, zero_mul])
  have hz2 : (2 * P.pow x n * c + b) ^ (2 * k1) = ((2 * P.pow x n
      * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat,
      pow_zero, mul_one])
  have hz3 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz4 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow x n * c + b) ^ k1) ^ 2
      * (((2 : 𝕜) ^ k1) ^ 2)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow x n + c * P.pow x n ^ 2 = (2 * P.pow x n
          * c + b) ^ (2 : ℤ) * (2 : 𝕜) ^ (-2 : ℤ)
          * c ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (2 * P.pow x n * c + b), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn3 : b + 2 * c * P.pow x n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := b + 2 * c * P.pow x n) (e := 2 * (k1 : 𝕜)) (r := ((2 * P.pow x n
      * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow x n = (2 * P.pow x n * c + b) by ring, hz2])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨H5, H6, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩,
      mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 (by norm_num)))) ((zpow_ne_zero k1 H3))⟩, ?_⟩
  ring

theorem rubi09_03Rule048FunctionTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule048FunctionTimesTrinomialPowerRewriting.heads rubi09_03Rule048FunctionTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule048FunctionTimesTrinomialPowerRewriting.heads], fun E _ => rubi09_03Rule048FunctionTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi09_03Rule048FunctionTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule048FunctionTimesTrinomialPowerRewriting.heads rubi09_03Rule048FunctionTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule048FunctionTimesTrinomialPowerRewriting.heads], fun E _ => rubi09_03Rule048FunctionTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
