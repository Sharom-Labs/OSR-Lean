module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules048To121OfXPowerAndQuadraticBinomialPowerByRewriting
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The split square roots include the case of a constant quadratic radicand. -/
def rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient : CalculusRule := { rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:169"
  conditions := [.gt (.var "a") (.int 0), .ge (.int 0) (.var "b")] }

theorem rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient_holds_real : rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient, rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting,
      List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    simp only [real_root_two, real_root_defined_two, real_lt, true_and, and_true] at hc hF ⊢
    obtain ⟨ha, hb⟩ := hc
    have hr : 0 ≤ -1 * b * a⁻¹ := by
      have : -1 * b * a⁻¹ = -b * a⁻¹ := by ring
      rw [this]
      exact mul_nonneg (by rcases hb with h | h <;> linarith) (inv_pos.2 ha).le
    have hF0 := hF.2
    have hw := right_ne_zero_of_mul hF0
    have hl := left_ne_zero_of_mul hF0
    obtain ⟨q1, q2, q3⟩ := sqrt_mul_conjugate_linear_factors ha (Real.mul_self_sqrt hr) (pos_of_real_sqrt_ne_zero hw)
    have p1 := (Real.sqrt_pos.2 q1).ne'
    have p2 := (Real.sqrt_pos.2 q2).ne'
    have p3 := (Real.sqrt_pos.2 ha).ne'
    have hl1 := left_ne_zero_of_mul hl
    have hl2 := right_ne_zero_of_mul hl
    refine ⟨⟨⟨⟨hF.1.1, ⟨ha.ne', hr⟩, q1.le⟩, ⟨ha.ne', hr⟩, q2.le⟩, mul_ne_zero (mul_ne_zero hl p1) p2⟩,
      ⟨ha.le, p3⟩, ?_⟩
    rw [← q3]
    field_simp
  · simp only [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient, rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting,
      List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF hG ⊢


/-- The constant root is extracted from a defined, nonconstant integrand. -/
def splitQuadraticRootSample : String → ℝ
  | "b" => 0
  | "a" => 4
  | _ => 1

theorem rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient_instance :
    (∀ c ∈ rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real splitQuadraticRootSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update splitQuadraticRootSample "x" 1) rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient.body ∧
    ¬ (∀ c ∈ rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real splitQuadraticRootSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, splitQuadraticRootSample, real_lt]
  · norm_num [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNonpositiveQuadraticCoefficient, rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, DefinedWithPowers, evalWithPowers,
      splitQuadraticRootSample, Function.update, Expr.closed, PowerExtension.real,
      real_root_two, real_root_defined_two]
  · intro h
    have hb := h (.gt (.int 0) (.var "b")) (by simp [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingNondegenerate])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, splitQuadraticRootSample, real_lt] at hb

end OSR.Rubi
