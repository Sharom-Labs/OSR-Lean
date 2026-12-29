module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
import OSR.Toolkit.RealRule
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Cancelling the secant or cosecant in a real powered linear combination

The secant (respectively cosecant) is the reciprocal of the scale used to
turn the tangent (respectively cotangent) binomial into a linear combination.
Their orders must add to zero. The real source already ensures positivity of
the reciprocal scale at a nonintegral order; at integral orders the ordinary
integer multiplication law works on either sign. No parity test is needed.

In the secant case the balance gives the identity

    cos(v) * (a + b*tan(v)) = a*cos(v) + b*sin(v).

For the cosecant case the scale is `sin(v)`, and the numerator is the same
linear combination with the cosine coefficient first. The source needs both
the reciprocal and the tangent or cotangent to exist. Consequently the scale
cannot vanish; the rewriting does not assign a value at any of those poles.

When the scale is negative, the real input has a nonzero reciprocal with
negative sign; its source power is defined only at integral order. Taking the
negative of that order preserves integrality for the second factor. When the
scale is positive, multiplication by it preserves the positive branch of the
other base, and the reciprocal power uses ordinary real logarithms.
Thus the real product proof draws its sign information from the input
instead of replacing the parity test with a global sign assumption.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_reciprocal_power_product {u v m n : ℝ} (hmn : m+n=0)
    (hu : 0 < u⁻¹ ∨ u⁻¹ ≠ 0 ∧ ∃ k : ℤ, m = k)
    (hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, n = k) :
    (0 < u*v ∨ u*v ≠ 0 ∧ ∃ k : ℤ, n = k) ∧ (u*v)^n = (u⁻¹)^m*v^n := by
  have hm : m = -n := by linarith
  have hn : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, n = k := hu.imp inv_pos.mp fun ⟨h,k,hk⟩ =>
    ⟨(fun h0 => h (by simp [h0])), -k, by push_cast; linarith⟩
  obtain ⟨h,e⟩ := RealRule.mul_rpow hn hv
  refine ⟨h, e.trans ?_⟩
  congr 1
  rcases hn with hp | ⟨h,k,rfl⟩
  · rw [hm, Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv]
  · rw [hm, ← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, inv_zpow, zpow_neg, inv_inv]

/-- The cancellation requires opposite orders, not an odd order. -/
def rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingAtOppositeOrders : CalculusRule := { rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingAtOppositeOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:92"
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingAtOppositeOrders_holds_real : rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingAtOppositeOrders.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingAtOppositeOrders, rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "v" = v at *
  obtain ⟨⟨_, hp⟩, ht, hq⟩ := hF
  have ht0 := L.fn.tan_ne _ ht
  have e : a * FieldInterpretation.real.cos v + b * FieldInterpretation.real.sin v = FieldInterpretation.real.cos v * (a + b * FieldInterpretation.real.tan v) := by rw [L.fn.tan_eq]; field_simp
  rw [L.fn.sec_eq] at hp ⊢
  rw [e]
  exact real_reciprocal_power_product hc hp hq

/-- The cancellation requires opposite orders, not an odd order. -/
def rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingAtOppositeOrders : CalculusRule := { rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting with
  id := "integration.rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingAtOppositeOrders"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m:93"
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0)] }

theorem rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingAtOppositeOrders_holds_real : rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingAtOppositeOrders.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingAtOppositeOrders, rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "v" = v at *
  obtain ⟨⟨_, hp⟩, ht, hq⟩ := hF
  have ht0 := L.fn.cot_ne _ ht
  have e : b * FieldInterpretation.real.cos v + a * FieldInterpretation.real.sin v = FieldInterpretation.real.sin v * (a + b * FieldInterpretation.real.fn .cot v) := by rw [L.fn.cot_eq]; field_simp; ring
  rw [L.fn.csc_eq] at hp ⊢
  rw [e]
  exact real_reciprocal_power_product hc hp hq

end OSR.Rubi
