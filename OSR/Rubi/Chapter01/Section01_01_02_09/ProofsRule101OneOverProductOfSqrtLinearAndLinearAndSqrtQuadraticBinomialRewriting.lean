module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.9 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting` with a change: the absolute values |1 + b x²/a|, |1 - √(-b/a) x|, and |1 + √(-b/a) x|
under the roots, in the coefficient and in the integral that remains. The variant holds for both
signs of a, with the condition -b/a > 0. Without it: over ℝ the printed result contains √(1 + b
x²/a), which has no value for a < 0 where the integrand has one. The printed form is right over ℝ
exactly for a > 0, and RUBI uses the rule when a is not known to be positive. -/
def rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingCorrected : CalculusRule := {rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting with
  id := rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting.id ++ "Corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))) (.int 2))) (.int (-1)))))]
  conditions := [.gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 0)]}

theorem rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingCorrected_holds_real : rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingCorrected.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hq := Real.mul_self_sqrt hc.2.le
    have ha : a ≠ 0 := hc.1
    have hF0 := hF.2
    obtain ⟨⟨h1, h2⟩, h3⟩ := mul_ne_zero_iff.1 hF0 |>.imp mul_ne_zero_iff.1 id
    have hv := pos_of_real_sqrt_ne_zero h3
    have hr := sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hv (by field_simp)
    have hp : √|1 + -1 * √(-1 * b * a⁻¹) * x| * √|1 + √(-1 * b * a⁻¹) * x| = √|1 + b * x ^ 2 * a⁻¹| := by
      rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul]
      congr 2
      linear_combination -x ^ 2 * hq
    have h4 := hr.2
    rw [← hp] at h4
    have h5 := left_ne_zero_of_mul h4
    have h6 := right_ne_zero_of_mul h4
    have n1 := abs_nonneg (1 + b * x ^ 2 * a⁻¹)
    have n2 := abs_nonneg (1 + -1 * √(-1 * b * a⁻¹) * x)
    have n3 := abs_nonneg (1 + √(-1 * b * a⁻¹) * x)
    have n4 := hc.2.le
    have n5 := hF.1
    have h7 := hr.2
    have h8 := (Real.sqrt_pos.2 hv).ne'
    refine ⟨⟨by tauto, mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h1) h5) h6⟩, by tauto, ?_⟩
    rw [← hp]
    generalize √(-1 * b * a⁻¹) = q at *
    generalize √|1 + -1 * q * x| = A at *
    generalize √|1 + q * x| = B at *
    field_simp

  · simp only [rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have ha : a ≠ 0 := hc.1
    have hx := pos_of_real_sqrt_ne_zero (right_ne_zero_of_mul hF.2)
    have hy := pos_of_real_sqrt_ne_zero (right_ne_zero_of_mul hG.2)
    rw [(sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := a) (r := 1 + b * y ^ 2 * a⁻¹) hy (by field_simp)).1]

end OSR.Rubi
