module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
public import OSR.Toolkit.ConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! An unknown function of a trigonometric or hyperbolic function. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_07_05Rule083FunctionOfTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule083FunctionOfTanSubstitution.x rubi04_07_05Rule083FunctionOfTanSubstitution.conditions rubi04_07_05Rule083FunctionOfTanSubstitution.body rubi04_07_05Rule083FunctionOfTanSubstitution.result
      rubi04_07_05Rule083FunctionOfTanSubstitution.integrals rubi04_07_05Rule083FunctionOfTanSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_half_linear_argument (e := "e") K ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int 2) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_one_of_quadratic_derivative K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule083FunctionOfTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule083FunctionOfTanSubstitution.heads rubi04_07_05Rule083FunctionOfTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule083FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule083FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule083FunctionOfTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule083FunctionOfTanSubstitution.heads rubi04_07_05Rule083FunctionOfTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule083FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule083FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.x rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.conditions rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.body rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.result
      rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.integrals rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_half_linear_argument (e := "e") K ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int 2) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_one_of_quadratic_derivative K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule072FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.conditions
      rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.body rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.result rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.integrals := by
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    fun env hc x y hx hy => ?_
  · simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt] at hc hF ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂⟩ := hc
    obtain ⟨hu, ⟨hv, h⟩, hV⟩ := hF
    simp only [hk, hu, hv, hk', true_and]
    obtain ⟨ha, d, d', -, e⟩ := h.nested_rule k hV h₁ h₂
    exact ⟨d, ⟨⟨.of_int_exponent ha k, h, hV.sub_int k⟩, d', d'.pow_ne⟩, by rw [mul_left_comm, e]⟩
  · simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow, pow_defined_iff_real,
          realWithHeads_lt] at hc hx hy ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂⟩ := hc
    simp only [hk']
    rw [(hx.2.1.2.nested_rule k hx.2.2 h₁ h₂).2.2.2.1,
      (hy.2.1.2.nested_rule k hy.2.2 h₁ h₂).2.2.2.1]

theorem rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.heads rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.heads], fun E _ => rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting_holds_real_with_heads_aux E⟩

/-- The range of `rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting` over ℝ: the formula holds for all functions exactly for these parameters,
    if `d ≠ 0`,
provided the integrand has a value for some functions. -/
theorem rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting_holds_iff_exponents_in_range (env : String → ℝ) (hd : env "d" ≠ 0)
    (hv : ∃ (E : HeadInterpretation ℝ) (x : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update env "x" x) rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.body) :
    (∀ E : HeadInterpretation ℝ, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.int (.fn "k" (.args
        [.var "n"]))) →
      ReductionHoldsAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.body rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.result
          rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting.integrals) ↔
        ((∃ i : ℤ, env "n" = i) ∨ (∃ i : ℤ, env "n" * env "p" * 2⁻¹ = i) ∨ (¬ ∃ i : ℤ,
            env "p" = i) ∨
          ∃ i : ℤ, (env "p" + 1) * 2⁻¹ = i) ∧
        ((∃ i : ℤ, env "n" = i) ∨ (∃ i : ℤ, env "n" * env "p" = i) ∨ (¬ ∃ i : ℤ, env "p" = i) ∨
          0 < env "a") := by
  constructor
  · intro h
    obtain ⟨E, x, hx⟩ := hv
    have hx := ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hx
    simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
        evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
        pow_defined_iff_real, realWithHeads_lt] at hx
    have hb : env "b" ≠ 0 := left_ne_zero_of_mul hx.2.1.2.ne_zero
    have ha : env "a" ≠ 0 := left_ne_zero_of_mul hx.2.2.ne_zero
    by_cases hn : ∃ i : ℤ, env "n" = i
    · exact ⟨.inl hn, .inl hn⟩
    by_cases hp : ∃ i : ℤ, env "p" = i
    swap
    · exact ⟨.inr (.inr (.inl hp)), .inr (.inr (.inl hp))⟩
    obtain ⟨j, hj⟩ := hp
    have key : 0 < env "a" * (-1) ^ env "p" → ∃ i : ℤ, env "n" * env "p" = i := by
      intro h0
      by_contra hnp
      let f : String → ℝ → ℝ := fun s _ =>
        if s = "k" then 0 else if s = "F" then -(env "b")⁻¹ else 1
      have e : ∀ y, env "b" * f "F" y = -1 := fun y => by
        simp only [f, String.reduceEq, ite_false, ite_true]
        rw [mul_neg, mul_inv_cancel₀ hb]
      have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
          (.fn "k" (.args [.var "n"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
          simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
            evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
            Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
            Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
            pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]; exact ⟨0, by
            simp [f]⟩)
      refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_integral_undefined (fun v => ?_) (fun v => ?_)
        (h (realFunctionsOfHeads f) hk)
      · simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined, e]
        exact ⟨.inr ⟨by norm_num, j, hj⟩, .inl h0⟩
      · simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined, e]
        exact fun hd => hnp (hd.exists_int_of_not_pos (by norm_num))
    rcases Int.even_or_odd j with hje | hjo
    · have ha0 : 0 < env "a" := by
        have h1 := hx.2.2.pos hn
        have h2 : 0 < (env "b" * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * x]) ^
            env "p" := by
          rw [hj, Real.rpow_intCast]
          exact hje.zpow_pos hx.2.1.2.ne_zero
        exact pos_of_mul_pos_left h1 h2.le
      refine ⟨?_, .inr (.inr (.inr ha0))⟩
      obtain ⟨l, hl⟩ := key (by rw [RealPowerIsDefined.neg_one_even hj hje, mul_one]; exact ha0)
      rcases Int.even_or_odd l with ⟨r, hr⟩ | hlo
      · exact .inr (.inl ⟨r, by rw [hl, hr]; push_cast; ring⟩)
      exfalso
      let f : String → ℝ → ℝ := fun s y => if s = "k" then 0 else if s = "F" then
        if y = env "c" then (env "b")⁻¹ else -(env "b")⁻¹ else 1
      have ek : ∀ y, f "k" y = 0 := fun y => rfl
      have e₀ : env "b" * f "F" (env "c" + env "d" * 0) = 1 := by
        simp only [f, String.reduceEq, ite_false, ite_true, mul_zero, add_zero]
        exact mul_inv_cancel₀ hb
      have e₁ : ∀ v, v ≠ 0 → env "b" * f "F" (env "c" + env "d" * v) = -1 := fun v hv => by
        have : env "c" + env "d" * v ≠ env "c" := by simp [hd, hv]
        simp only [f, String.reduceEq, ite_false, ite_true, this]
        rw [mul_neg, mul_inv_cancel₀ hb]
      have z : env "n" + -1 * 0 = env "n" := by ring
      have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
          (.fn "k" (.args [.var "n"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
          simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
            evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
            Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
            Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
            pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]; exact ⟨0, by
            simp [f]⟩)
      refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_factor_jump (c₀ := env "a" ^ env "n")
        (c₁ := -env "a" ^ env "n") (by decide) (fun v => ?_)
        (by have := Real.rpow_pos_of_pos ha0 (env "n"); linarith) ?_ (fun v hv => ?_)
        (h (realFunctionsOfHeads f) hk)
      · simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]
        rcases eq_or_ne v 0 with rfl | hv
        · rw [e₀]
          exact ⟨.inl one_pos, .inl (by rw [Real.one_rpow, mul_one]; exact ha0)⟩
        · rw [e₁ v hv]
          exact ⟨.inr ⟨by norm_num, j, hj⟩,
            .inl (by rw [RealPowerIsDefined.neg_one_even hj hje, mul_one]; exact ha0)⟩
      · simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined, ek, e₀, z]
        rw [Real.one_rpow, Real.one_rpow, Real.rpow_zero, mul_one, one_mul, inv_one, mul_one]
      · simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined, ek, e₁ v hv, z]
        rw [RealPowerIsDefined.neg_one_even hj hje, RealPowerIsDefined.neg_one_odd ((mul_comm _ _).trans hl) hlo,
          Real.rpow_zero, mul_one, one_mul, inv_neg, inv_one, mul_neg, mul_one]
    · refine ⟨.inr (.inr (.inr ?_)), ?_⟩
      · obtain ⟨r, hr⟩ := hjo
        exact ⟨r + 1, by rw [hj, hr]; push_cast; ring⟩
      · rcases lt_or_gt_of_ne ha with h0 | h0
        · exact .inr (.inl (key (by rw [RealPowerIsDefined.neg_one_odd hj hjo]; linarith)))
        · exact .inr (.inr (.inr h0))
  · intro h E hk t hF
    refine rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting_holds_real_with_heads_aux E env (fun c hc => ?_) t hF
    simp only [rubi04_07_05Rule069FunctionTimesPowerOfFunctionOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hk
    · refine ((InterpretationLaws.realWithHeads E).conditionHoldsWithPowers_iff_conditionHolds _ _).2 ?_
      simpa only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
          DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt] using h.1
    · refine ((InterpretationLaws.realWithHeads E).conditionHoldsWithPowers_iff_conditionHolds _ _).2 ?_
      simpa only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
          DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt] using h.2

end

end OSR.Rubi
