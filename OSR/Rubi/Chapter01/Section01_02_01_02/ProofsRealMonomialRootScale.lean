module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

/-! # Extracting a real monomial scale under a quadratic root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem rpow_mul_left_at_integer_or_positive {e x m : ℝ}
    (he : 0 < e ∨ ∃ k : ℤ, m = k) (h : 0 < e * x ∨ e * x ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, m = k) ∧ (e * x) ^ m = e ^ m * x ^ m ∧ x ^ m ≠ 0 := by
  rcases he with he | ⟨j, rfl⟩
  · exact rpow_mul_pos_left he h
  · have hx := right_ne_zero_of_mul (base_ne_zero_of_pow_defined h)
    refine ⟨.inr ⟨hx, j, rfl⟩, ?_, ?_⟩
    · simp only [Real.rpow_intCast, mul_zpow]
    · simpa only [Real.rpow_intCast] using zpow_ne_zero j hx

/-- At an integral order the real scale can be negative. -/
def rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewritingAtDefinedRealScale : CalculusRule := { rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting with
  id := "integration.rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewritingAtDefinedRealScale"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:79"
  conditions := [.or (.gt (.var "e") (.int 0)) (.int (.var "m"))] }

theorem rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewritingAtDefinedRealScale_holds_real : rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewritingAtDefinedRealScale.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewritingAtDefinedRealScale, rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting,
      List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "m" = m at *
    simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_lt] at hc hF ⊢
    obtain ⟨h1, h2, h3⟩ := rpow_mul_left_at_integer_or_positive hc hF.1
    refine ⟨⟨h1, hF.2⟩, ⟨hF.1, h1, h3⟩, ?_⟩
    field_simp
  · simp only [rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewritingAtDefinedRealScale, rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting,
      List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "m" = m at *
    simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_lt] at hc hF hG ⊢
    obtain ⟨-, h2, h3⟩ := rpow_mul_left_at_integer_or_positive hc hF.1
    obtain ⟨-, l2, l3⟩ := rpow_mul_left_at_integer_or_positive hc hG.1
    rw [h2, l2, mul_inv_cancel_right₀ h3, mul_inv_cancel_right₀ l3]

end OSR.Rubi
