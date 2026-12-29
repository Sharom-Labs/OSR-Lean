module

public import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRules015To037AndVersion4_16Rule001
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public noncomputable section

/-! # Absolute monomial factors on the source power domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem absolute_monomial_near {a n p t : ℝ}
    (hx : ∀ᶠ x in 𝓝 t, 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j)
    (hp : 0 < a * t ^ n ∨ a * t ^ n ≠ 0 ∧ ∃ j : ℤ, p = j) :
    ∃ K : ℝ, ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ (a * x ^ n) ^ p = K * |x| ^ (n * p) := by
  have hq : ContinuousAt (fun x : ℝ => a * x ^ n) t :=
    (Real.continuousAt_rpow_const t n (.inl (base_ne_zero_of_rpow_defined hx.self_of_nhds))).const_mul a
  obtain ⟨S, hS⟩ := eventually_rpow_eq_const_mul_abs_rpow hq hp
  refine ⟨S * |a| ^ p, (hx.and hS).mono fun x h => ⟨base_ne_zero_of_rpow_defined h.1, ?_⟩⟩
  have he : |x ^ n| = |x| ^ n := by
    rcases h.1 with hx | ⟨_, j, rfl⟩
    · rw [abs_of_pos (Real.rpow_pos_of_pos hx n), abs_of_pos hx]
    · rw [Real.rpow_intCast, Real.rpow_intCast, abs_zpow]
  rw [h.2.2, abs_mul_rpow, he, Real.rpow_mul (abs_nonneg _), mul_assoc]

def rubi01_01_01_01Rule026XPowerRewritingCorrectedAtEveryOuterOrder : CalculusRule := { rubi01_01_01_01Rule026XPowerRewritingCorrected with
  id := "integration.rubi01_01_01_01Rule026XPowerRewritingCorrectedAtEveryOuterOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:26"
  conditions := [] }

theorem rubi01_01_01_01Rule026XPowerRewritingCorrectedAtEveryOuterOrder_holds_real : rubi01_01_01_01Rule026XPowerRewritingCorrectedAtEveryOuterOrder.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  simp only [rubi01_01_01_01Rule026XPowerRewritingCorrectedAtEveryOuterOrder, rubi01_01_01_01Rule026XPowerRewritingCorrected, rubi01_01_01_01Rule026XPowerRewriting,
    List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
  DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
  Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
  Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
  Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
  zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
  IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
  List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "n" = n, env "p" = p at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined,
    true_and, and_true] at hF ⊢
  obtain ⟨K, hK⟩ := absolute_monomial_near (hF.mono fun _ h => h.1) hF.self_of_nhds.2
  refine ⟨K, hK.mono fun x hx h => ?_⟩
  have hx' := abs_pos.2 hx.1
  have hN := (Real.rpow_pos_of_pos hx' (n * p)).ne'
  refine ⟨.inl hx', ⟨h, .inl hx', hN⟩, ?_, hx.2.symm⟩
  rw [hx.2, mul_inv_cancel_right₀ hN]

theorem rubi01_01_01_01Rule026XPowerRewritingCorrectedAtEveryOuterOrder_instance_real :
    let env : String → ℝ := fun _ => 1
    (∀ c ∈ rubi01_01_01_01Rule026XPowerRewritingCorrectedAtEveryOuterOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" (-1)) rubi01_01_01_01Rule026XPowerRewritingCorrectedAtEveryOuterOrder.body := by
  norm_num [rubi01_01_01_01Rule026XPowerRewritingCorrectedAtEveryOuterOrder, rubi01_01_01_01Rule026XPowerRewritingCorrected, rubi01_01_01_01Rule026XPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

def rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedAtEveryOuterOrder : CalculusRule := { rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrected with
  id := "integration.rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedAtEveryOuterOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:37"
  conditions := [] }

theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedAtEveryOuterOrder_holds_real : rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedAtEveryOuterOrder.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  simp only [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedAtEveryOuterOrder, rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrected, rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting,
    List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
  DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
  Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
  Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
  Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
  zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
  IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
  List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "i" = i, env "m" = m, env "p" = p, env "u" = u at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined,
    true_and, and_true] at hF ⊢
  obtain ⟨K, hK⟩ := absolute_monomial_near (hF.mono fun _ h => h.2.1) hF.self_of_nhds.2.2
  refine ⟨K / |a| ^ (i * p), hK.mono fun x hx h => ?_⟩
  have hx' := abs_pos.2 hx.1
  have ha := left_ne_zero_of_mul (base_ne_zero_of_rpow_defined h.1)
  have hax := abs_pos.2 (mul_ne_zero ha hx.1)
  have hN := (Real.rpow_pos_of_pos hax (i * p)).ne'
  refine ⟨⟨h.1, .inl hax⟩, ⟨h.2, .inl hax, hN⟩, ?_, ?_⟩
  · rw [hx.2, abs_mul_rpow]
    have hA := (Real.rpow_pos_of_pos (abs_pos.2 ha) (i * p)).ne'
    have hX := (Real.rpow_pos_of_pos hx' (i * p)).ne'
    field_simp
  · rw [hx.2, abs_mul_rpow]
    have hA := (Real.rpow_pos_of_pos (abs_pos.2 ha) (i * p)).ne'
    field_simp

theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedAtEveryOuterOrder_instance_real :
    let env : String → ℝ := fun _ => 1
    (∀ c ∈ rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedAtEveryOuterOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" (-1)) rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedAtEveryOuterOrder.body := by
  norm_num [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrectedAtEveryOuterOrder, rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrected, rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit : CalculusRule := { rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrected with
  id := "integration.rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit"
  legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:14"
  conditions := [.defined (.fn "k" (.args [(.var "m")])), .nint (.var "m")] }

noncomputable def rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit.heads : List HeadSemantics := rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrected.heads

theorem rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit.heads rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit.heads, rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit, rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers] at hc
  generalize env "a" = a, env "n" = n, env "m" = m at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨hk, c1⟩ := hc
  refine ⟨Real.exp ((m) * Real.log (a)), .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  have hQ0 : 0 < a * x ^ n :=
    RealRule.pos_of_not_int (p := m) (fun ⟨j, hj⟩ => c1 j hj) (by assumption)
  have c2 : a ≠ 0 := left_ne_zero_of_mul hQ0.ne'
  have e0 : a * x ^ n = a * x ^ n := rfl
  have l0 : Real.log (a * x ^ n) = (Real.log (a) + (n * Real.log (x))) := by
    rw [e0]
    exact ((Real.log_mul c2 (rpow_ne_zero_of_defined m0)).trans (congrArg₂ (· + ·) rfl ((log_rpow_of_defined m0).trans (congrArg ((n) * ·) rfl))))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by assumption, .inl (ax hx)⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact .inl hQ0
      | exact .inl (ax c2)
      | exact .inl (ax hx)
      | exact (Real.rpow_pos_of_pos (ax hx) _).ne'
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c2, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((m) * Real.log (a)) * |x| ^ (m * n) = (a * x ^ n) ^ m := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c2, abs_rpow_eq_exp hx, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x])) * core


theorem rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun h _ => if h = "k" then 1/3 else 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "m" then 1/2 else 1
    (∀ c ∈ rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit.body := by
  norm_num [rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrectedWithAnySplit, rubi01_01_01_01Rule040FunctionTimesXPowerRewritingCorrected, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one]
  intro j hj
  have h : (2 : ℝ) * (j : ℝ) = 1 := by linarith
  have h' : (2 : ℤ) * j = 1 := by exact_mod_cast h
  omega

end OSR.Rubi
