module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedFactorPower
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.NestedAbsolutePowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.TwoLocalFactors

@[expose] public section

/-!
# Rubi section 1.1.3.6: the power of a multiple of x, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.heads rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_two_locally_constant_factors (by decide) fun env hc t hT => ?_
  simp only [rubi01_01_03_06Rule032XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < g * t ∨ g * t ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have N0 : t ≠ 0 := right_ne_zero_of_mul (ne_zero_of_rpow_defined D)
  have C0 : ContinuousAt (fun x : ℝ => x) t := continuousAt_id
  obtain ⟨κ, hκ⟩ := ((IsPositiveMultipleNear.abs C0 N0).const_mul g).rpow D
  refine ⟨e, f * κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rfl
  · rw [hf, mul_assoc, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

end OSR.Rubi
