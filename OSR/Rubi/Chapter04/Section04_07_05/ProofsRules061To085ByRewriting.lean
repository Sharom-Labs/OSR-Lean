module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
public import OSR.Toolkit.ConstantFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_07_05Rule082FunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule082FunctionUnevaluated.heads rubi04_07_05Rule082FunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule082FunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_05Rule082FunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule082FunctionUnevaluated.heads rubi04_07_05Rule082FunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule082FunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_05Rule085FunctionUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule085FunctionUnevaluated.heads rubi04_07_05Rule085FunctionUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule085FunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_07_05Rule085FunctionUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule085FunctionUnevaluated.heads rubi04_07_05Rule085FunctionUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule085FunctionUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate : CalculusRule := { rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting with
  id := rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0))] }

noncomputable def rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting.heads

theorem rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
        rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.conditions
      rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.body rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.result rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.integrals := by
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    fun env hc x y hx hy => ?_
  · simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate, rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt] at hc hF ⊢
    obtain ⟨⟨hk, k, hk'⟩, ho⟩ := hc
    obtain ⟨hu, hv, h⟩ := hF
    simp only [hk, hu, hv, hk', true_and]
    obtain ⟨ha, d, d', -, e⟩ := h.const_rule k ho
    exact ⟨d, ⟨⟨.of_int_exponent ha k, h.sub_int k⟩, d', d'.pow_ne⟩, by rw [mul_left_comm, e]⟩
  · simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate, rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow, pow_defined_iff_real,
          realWithHeads_lt] at hc hx hy ⊢
    obtain ⟨⟨hk, k, hk'⟩, ho⟩ := hc
    simp only [hk']
    rw [(hx.2.2.const_rule k ho).2.2.2.1, (hy.2.2.const_rule k ho).2.2.2.1]

theorem rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.heads
    rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.heads, rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting.heads],
        fun E _ => rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate_holds_real_with_heads_aux E⟩

/-- The range of `rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate` over ℝ: the formula holds for all functions exactly for
    these parameters,
provided the integrand has a value for some functions. -/
theorem rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate_holds_iff_exponents_in_range (env : String → ℝ)
    (hv : ∃ (E : HeadInterpretation ℝ) (x : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update env "x" x) rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.body) :
    (∀ E : HeadInterpretation ℝ, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.int (.fn "k" (.args
        [.var "p"]))) →
      ReductionHoldsAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.body
          rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.result rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate.integrals) ↔
        (∃ i : ℤ, env "p" = i) ∨ 0 < env "a" := by
  constructor
  · intro h
    obtain ⟨E, x, hx⟩ := hv
    have hx := ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hx
    simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate, rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
        DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
        pow_defined_iff_real, realWithHeads_lt] at hx
    by_contra hn
    rw [not_or, not_lt] at hn
    have ha : env "a" < 0 := lt_of_le_of_ne hn.2 (left_ne_zero_of_mul hx.2.2.ne_zero)
    let f : String → ℝ → ℝ := fun s _ => if s = "k" then 0 else if s = "v" then -1 else 1
    have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
        (.fn "k" (.args [.var "p"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
        simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate, rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
          DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
          realFunctionsOfHeads_fn_defined]; exact ⟨0, by simp [f]⟩)
    refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_integral_undefined (fun v => ?_) (fun v => ?_)
      (h (realFunctionsOfHeads f) hk)
    · simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate, rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
        DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
        pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]
      exact .inl (by simp only [f, String.reduceEq, ite_false, ite_true]; linarith)
    · simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate, rubi04_07_05Rule079FunctionTimesFunctionPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
        DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
        pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]
      exact fun hd => hn.1 (hd.exists_int_of_not_pos (by
          simp only [f, String.reduceEq, ite_false, ite_true]; norm_num))
  · intro h E hk t hF
    refine rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate_holds_real_with_heads_aux E env (fun c hc => ?_) t hF
    simp only [rubi04_07_05Rule079FunctionTimesFunctionPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hk
    · refine ((InterpretationLaws.realWithHeads E).conditionHoldsWithPowers_iff_conditionHolds _ _).2 ?_
      simpa only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
          DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt] using h

def rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate : CalculusRule := { rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting with
  id := rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .or (.int (.var "p")) (.or (.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .mul (.var "m") (.var "p")) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "p")) (.or (.nint (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "p")) (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.or (.nint (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.var "m") (.var "p"))))),
    .or (.int (.var "p")) (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))) (.or (.nint (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.var "n") (.var "p")))))] }

noncomputable def rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.heads

theorem rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
        rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.conditions
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.body rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.result rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.integrals := by
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    fun env hc x y hx hy => ?_
  · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt] at hc hF ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂, h₃, h₄⟩ := hc
    obtain ⟨hu, ⟨⟨hv, d₁⟩, hw, d₂⟩, h⟩ := hF
    simp only [hk, hu, hv, hw, hk', true_and]
    obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, e, e'⟩ := RealPowerIsDefined.product_rule k d₁ d₂ h h₁ h₂ h₃ h₄
    exact ⟨⟨e₁, e₂⟩, ⟨⟨⟨d₁, d₂⟩, h.sub_int k⟩, ⟨e₃, e₄⟩, mul_ne_zero e₃.pow_ne e₄.pow_ne⟩,
      by rw [e, one_mul, mul_assoc, e']⟩
  · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow, pow_defined_iff_real,
          realWithHeads_lt] at hc hx hy ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂, h₃, h₄⟩ := hc
    obtain ⟨-, ⟨⟨-, d₁⟩, -, d₂⟩, h⟩ := hx
    obtain ⟨-, ⟨⟨-, d₃⟩, -, d₄⟩, h'⟩ := hy
    simp only [hk']
    rw [(RealPowerIsDefined.product_rule k d₁ d₂ h h₁ h₂ h₃ h₄).2.2.1,
      (RealPowerIsDefined.product_rule k d₃ d₄ h' h₁ h₂ h₃ h₄).2.2.1]

theorem rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.heads
    rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.heads, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.heads],
        fun E _ => rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate_holds_real_with_heads_aux E⟩

/-- The range of `rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate` over ℝ: the formula holds for all functions exactly for
    these parameters. -/
theorem rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate_holds_iff_exponents_in_range (env : String → ℝ) :
    (∀ E : HeadInterpretation ℝ, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.int (.fn "k" (.args
        [.var "p"]))) →
      ReductionHoldsAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.body
          rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.result rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate.integrals) ↔
        ((∃ i : ℤ, env "p" = i) ∨ (¬ ∃ i : ℤ, env "m" * 2⁻¹ = i) ∨
          ∃ i : ℤ, env "m" * env "p" * 2⁻¹ = i) ∧
        ((∃ i : ℤ, env "p" = i) ∨ (¬ ∃ i : ℤ, env "n" * 2⁻¹ = i) ∨
          ∃ i : ℤ, env "n" * env "p" * 2⁻¹ = i) ∧
        ((∃ i : ℤ, env "p" = i) ∨ (¬ ∃ i : ℤ, (env "m" + 1) * 2⁻¹ = i) ∨
          (¬ ∃ i : ℤ, (env "n" + 1) * 2⁻¹ = i) ∨ ∃ i : ℤ, env "m" * env "p" = i) ∧
        ((∃ i : ℤ, env "p" = i) ∨ (¬ ∃ i : ℤ, (env "m" + 1) * 2⁻¹ = i) ∨
          (¬ ∃ i : ℤ, (env "n" + 1) * 2⁻¹ = i) ∨ ∃ i : ℤ, env "n" * env "p" = i) := by
  constructor
  · intro h
    by_cases hp : ∃ i : ℤ, env "p" = i
    · exact ⟨.inl hp, .inl hp, .inl hp, .inl hp⟩
    have int_two : ∀ {t : ℝ} {i : ℤ}, t * 2⁻¹ = i → t = ((i + i : ℤ) : ℝ) := fun h => by
      push_cast
      linear_combination 2 * h
    have int_odd : ∀ {t : ℝ} {i : ℤ}, (t + 1) * 2⁻¹ = i → t = ((2 * (i - 1) + 1 : ℤ) : ℝ) :=
      fun h => by
        push_cast
        linear_combination 2 * h
    have hm : (∃ i : ℤ, env "m" * 2⁻¹ = i) → ∃ i : ℤ, env "m" * env "p" * 2⁻¹ = i := by
      rintro ⟨i, hi⟩
      have hi := int_two hi
      have hie : Even (i + i) := ⟨i, rfl⟩
      have e1 : (-1 : ℝ) ^ env "m" = 1 := RealPowerIsDefined.neg_one_even hi hie
      have key : ∃ l : ℤ, env "m" * env "p" = l := by
        by_contra hl
        let f : String → ℝ → ℝ := fun s _ =>
          if s = "k" then 0 else if s = "v" then -1 else if s = "w" then 1 else 1
        have ev : ∀ y, f "v" y = -1 := fun y => rfl
        have ew : ∀ y, f "w" y = 1 := fun y => rfl
        have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
            (.fn "k" (.args [.var "p"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
            simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
              evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
              not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
              true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
              false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
              Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
              one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
              realFunctionsOfHeads_fn_defined]; exact ⟨0, by simp [f]⟩)
        refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_integral_undefined (fun v => ?_) (fun v => ?_)
          (h (realFunctionsOfHeads f) hk)
        · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
            evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
            realFunctionsOfHeads_fn_defined, ev, ew]
          rw [e1, Real.one_rpow, mul_one]
          exact ⟨⟨.inr ⟨by norm_num, _, hi⟩, .inl one_pos⟩, .inl one_pos⟩
        · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
            evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
            realFunctionsOfHeads_fn_defined, ev, ew]
          exact fun hd => hl (hd.1.exists_int_of_not_pos (by norm_num))
      obtain ⟨l, hl⟩ := key
      rcases Int.even_or_odd l with ⟨r, hr⟩ | hlo
      · exact ⟨r, by rw [hl, hr]; push_cast; ring⟩
      exfalso
      let f : String → ℝ → ℝ := fun s y => if s = "k" then 0 else if s = "v" then
        if y = 0 then 1 else -1 else 1
      have ek : ∀ y, f "k" y = 0 := fun y => rfl
      have eo : ∀ y, f "w" y = 1 := fun y => rfl
      have e₀ : f "v" 0 = 1 := by simp [f]
      have e₁ : ∀ v, v ≠ 0 → f "v" v = -1 := fun v hv => by simp [f, hv]
      have z : env "p" + -1 * 0 = env "p" := by ring
      have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
          (.fn "k" (.args [.var "p"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
          simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
            evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
            realFunctionsOfHeads_fn_defined]; exact ⟨0, by simp [f]⟩)
      refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_factor_jump (c₀ := 1) (c₁ := -1) (by decide)
        (fun v => ?_) (by norm_num) ?_ (fun v hv => ?_) (h (realFunctionsOfHeads f) hk)
      · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
          DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
          realFunctionsOfHeads_fn_defined, eo]
        rcases eq_or_ne v 0 with rfl | hv
        · rw [e₀, Real.one_rpow, Real.one_rpow, mul_one]
          exact ⟨⟨.inl one_pos, .inl one_pos⟩, .inl one_pos⟩
        · rw [e₁ v hv, e1, Real.one_rpow, mul_one]
          exact ⟨⟨.inr ⟨by norm_num, _, hi⟩, .inl one_pos⟩, .inl one_pos⟩
      · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
          DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
          realFunctionsOfHeads_fn_defined, ek, e₀, eo, z, Real.one_rpow, mul_one, inv_one]
      · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
          DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
          realFunctionsOfHeads_fn_defined, ek, e₁ v hv, eo, z, e1, Real.one_rpow, mul_one, one_mul,
          RealPowerIsDefined.neg_one_odd hl hlo, inv_neg, inv_one]
    have hn : (∃ i : ℤ, env "n" * 2⁻¹ = i) → ∃ i : ℤ, env "n" * env "p" * 2⁻¹ = i := by
      rintro ⟨i, hi⟩
      have hi := int_two hi
      have hie : Even (i + i) := ⟨i, rfl⟩
      have e1 : (-1 : ℝ) ^ env "n" = 1 := RealPowerIsDefined.neg_one_even hi hie
      have key : ∃ l : ℤ, env "n" * env "p" = l := by
        by_contra hl
        let f : String → ℝ → ℝ := fun s _ =>
          if s = "k" then 0 else if s = "v" then 1 else if s = "w" then -1 else 1
        have ev : ∀ y, f "v" y = 1 := fun y => rfl
        have ew : ∀ y, f "w" y = -1 := fun y => rfl
        have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
            (.fn "k" (.args [.var "p"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
            simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
              evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
              not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
              true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
              false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
              Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
              one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
              realFunctionsOfHeads_fn_defined]; exact ⟨0, by simp [f]⟩)
        refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_integral_undefined (fun v => ?_) (fun v => ?_)
          (h (realFunctionsOfHeads f) hk)
        · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
            evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
            realFunctionsOfHeads_fn_defined, ev, ew]
          rw [e1, Real.one_rpow, mul_one]
          exact ⟨⟨.inl one_pos, .inr ⟨by norm_num, _, hi⟩⟩, .inl one_pos⟩
        · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
            evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
            realFunctionsOfHeads_fn_defined, ev, ew]
          exact fun hd => hl (hd.2.exists_int_of_not_pos (by norm_num))
      obtain ⟨l, hl⟩ := key
      rcases Int.even_or_odd l with ⟨r, hr⟩ | hlo
      · exact ⟨r, by rw [hl, hr]; push_cast; ring⟩
      exfalso
      let f : String → ℝ → ℝ := fun s y => if s = "k" then 0 else if s = "w" then
        if y = 0 then 1 else -1 else 1
      have ek : ∀ y, f "k" y = 0 := fun y => rfl
      have eo : ∀ y, f "v" y = 1 := fun y => rfl
      have e₀ : f "w" 0 = 1 := by simp [f]
      have e₁ : ∀ v, v ≠ 0 → f "w" v = -1 := fun v hv => by simp [f, hv]
      have z : env "p" + -1 * 0 = env "p" := by ring
      have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
          (.fn "k" (.args [.var "p"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
          simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
            evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
            realFunctionsOfHeads_fn_defined]; exact ⟨0, by simp [f]⟩)
      refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_factor_jump (c₀ := 1) (c₁ := -1) (by decide)
        (fun v => ?_) (by norm_num) ?_ (fun v hv => ?_) (h (realFunctionsOfHeads f) hk)
      · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
          DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
          realFunctionsOfHeads_fn_defined, eo]
        rcases eq_or_ne v 0 with rfl | hv
        · rw [e₀, Real.one_rpow, Real.one_rpow, mul_one]
          exact ⟨⟨.inl one_pos, .inl one_pos⟩, .inl one_pos⟩
        · rw [e₁ v hv, e1, Real.one_rpow, mul_one]
          exact ⟨⟨.inl one_pos, .inr ⟨by norm_num, _, hi⟩⟩, .inl one_pos⟩
      · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
          DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
          realFunctionsOfHeads_fn_defined, ek, e₀, eo, z, Real.one_rpow, mul_one, inv_one]
      · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
          DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
          realFunctionsOfHeads_fn_defined, ek, e₁ v hv, eo, z, e1, Real.one_rpow, mul_one, one_mul,
          RealPowerIsDefined.neg_one_odd hl hlo, inv_neg, inv_one]
    have odd : (∃ i : ℤ, (env "m" + 1) * 2⁻¹ = i) → (∃ i : ℤ, (env "n" + 1) * 2⁻¹ = i) →
        (∃ i : ℤ, env "m" * env "p" = i) ∧ ∃ i : ℤ, env "n" * env "p" = i := by
      rintro ⟨i, hi⟩ ⟨l, hl⟩
      have hi := int_odd hi
      have hl := int_odd hl
      have e1 : (-1 : ℝ) ^ env "m" = -1 := RealPowerIsDefined.neg_one_odd hi ⟨_, rfl⟩
      have e2 : (-1 : ℝ) ^ env "n" = -1 := RealPowerIsDefined.neg_one_odd hl ⟨_, rfl⟩
      by_contra hno
      let f : String → ℝ → ℝ := fun s _ =>
        if s = "k" then 0 else if s = "v" then -1 else if s = "w" then -1 else 1
      have ev : ∀ y, f "v" y = -1 := fun y => rfl
      have ew : ∀ y, f "w" y = -1 := fun y => rfl
      have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
          (.fn "k" (.args [.var "p"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
          simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
            evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
            not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
            true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
            false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
            Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
            one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
            realFunctionsOfHeads_fn_defined]; exact ⟨0, by simp [f]⟩)
      refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_integral_undefined (fun v => ?_) (fun v => ?_)
        (h (realFunctionsOfHeads f) hk)
      · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
          DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
          realFunctionsOfHeads_fn_defined, ev, ew]
        rw [e1, e2]
        exact ⟨⟨.inr ⟨by norm_num, _, hi⟩, .inr ⟨by norm_num, _, hl⟩⟩, .inl (by norm_num)⟩
      · simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
          DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
          not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
          true_and, and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and,
          false_or, Int.reduceNeg, Int.reduceLT, forall_const, forall_true_left, zpow_neg_one,
          Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
          one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply,
          realFunctionsOfHeads_fn_defined, ev, ew]
        exact fun hd => hno ⟨hd.1.exists_int_of_not_pos (by norm_num), hd.2.exists_int_of_not_pos (by norm_num)⟩
    refine ⟨.inr (not_or_of_imp hm), .inr (not_or_of_imp hn), .inr ?_, .inr ?_⟩
    · rw [← or_assoc, ← not_and_or]
      exact not_or_of_imp fun h => (odd h.1 h.2).1
    · rw [← or_assoc, ← not_and_or]
      exact not_or_of_imp fun h => (odd h.1 h.2).2
  · intro h E hk t hF
    refine rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate_holds_real_with_heads_aux E env (fun c hc => ?_) t hF
    simp only [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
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
          pow_defined_iff_real, realWithHeads_lt] using h.2.1
    · refine ((InterpretationLaws.realWithHeads E).conditionHoldsWithPowers_iff_conditionHolds _ _).2 ?_
      simpa only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
          DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt] using h.2.2.1
    · refine ((InterpretationLaws.realWithHeads E).conditionHoldsWithPowers_iff_conditionHolds _ _).2 ?_
      simpa only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
          DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt] using h.2.2.2

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting.conditions rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting.body rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting.result rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hb₀ : a + b * I.cos (d + e * x) ^ 2 + c * I.sin (d + e * x) ^ 2 =
      a + c := by
    linear_combination I.cos (d + e * x) ^ 2 * hc.1 + c * L.fn.sq (d + e * x)
  simp only [hb₀] at hF ⊢
  refine ⟨by tauto, ?_⟩
  first
    | trivial
    | ring1
    | exact ⟨by tauto, by ring1⟩

theorem rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting.heads rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting.heads], fun E _ => rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting.heads rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting.heads], fun E _ => rubi04_07_05Rule061FunctionTimesPowerOfSumOfCosAndSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting.conditions rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting.body rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting.result rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hs : I.cos (d + e * x) ≠ 0 := L.fn.tan_ne _ (by tauto)
  have hb₀ : a + b * I.tan (d + e * x) ^ 2 + c * I.fn .sec (d + e * x) ^ 2 =
      a + c := by
    linear_combination I.tan (d + e * x) ^ 2 * hc.1 - c * L.fn.tan_sq_sec hs
  simp only [hb₀] at hF ⊢
  refine ⟨by tauto, ?_⟩
  first
    | trivial
    | ring1
    | exact ⟨by tauto, by ring1⟩

theorem rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting.heads rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting.heads], fun E _ => rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting.heads rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting.heads], fun E _ => rubi04_07_05Rule062FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting.conditions rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting.body rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting.result rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hs : I.sin (d + e * x) ≠ 0 := L.fn.cot_ne _ (by tauto)
  have hb₀ : a + b * I.fn .cot (d + e * x) ^ 2 + c * I.fn .csc (d + e * x) ^ 2 =
      a + c := by
    linear_combination I.fn .cot (d + e * x) ^ 2 * hc.1 - c * L.fn.cot_sq_eq_csc_sq_sub_one hs
  simp only [hb₀] at hF ⊢
  refine ⟨by tauto, ?_⟩
  first
    | trivial
    | ring1
    | exact ⟨by tauto, by ring1⟩

theorem rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting.heads rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting.heads], fun E _ => rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting.heads rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting.heads], fun E _ => rubi04_07_05Rule063FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting.conditions rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting.body rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting.result rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨⟨n, rfl⟩, ⟨k, rfl⟩, -⟩ := hc
  have hs : I.cos (c + d * x) ≠ 0 := L.fn.tan_ne _ (by tauto)
  have ht : P.powDefined (I.tan (c + d * x)) n := by tauto
  have hv : I.sin (c + d * x) ≠ 0 := fun h => L.pow.ne_zero _ _ ht (by
      rw [L.fn.tan_eq, h, zero_mul])
  have hp : P.powDefined (a * P.pow (I.tan (c + d * x)) n + b * P.pow (I.fn .sec
      (c + d * x)) n) k := by
    tauto
  have hb₀ : a * P.pow (I.tan (c + d * x)) n + b * P.pow (I.fn .sec (c + d * x)) n =
      I.fn .sec (c + d * x) ^ n * (b + a * I.sin (c + d * x) ^ n) := by
    rw [L.pow.pow_int, L.pow.pow_int, L.fn.tan_eq, L.fn.sec_eq, mul_zpow]
    ring
  rw [hb₀] at hp ⊢
  have h₀ := L.pow.ne_zero _ _ hp
  have hse : I.fn .sec (c + d * x) ≠ 0 := by
    rw [L.fn.sec_eq]
    exact inv_ne_zero hs
  have e₁ := L.pow.int_defined _ (n * k) hse
  have e₂ := L.pow.int_defined _ n hv
  have e₃ := L.pow.int_defined _ k (right_ne_zero_of_mul h₀)
  have e₄ := L.pow.pow_int (I.fn .sec (c + d * x)) (n * k)
  rw [Int.cast_mul] at e₁ e₄
  rw [← L.pow.pow_int (I.sin (c + d * x)) n] at e₃ ⊢
  refine ⟨by tauto, ?_⟩
  rw [e₄, L.pow.pow_int _ k, L.pow.pow_int _ k, mul_zpow, zpow_mul]
  ring

theorem rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting.heads rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting.heads], fun E _ => rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting.heads rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting.heads], fun E _ => rubi04_07_05Rule072FunctionTimesPowerOfSumOfTanAndSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting.conditions rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting.body rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting.result rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨⟨n, rfl⟩, ⟨k, rfl⟩, -⟩ := hc
  have hs : I.sin (c + d * x) ≠ 0 := L.fn.cot_ne _ (by tauto)
  have ht : P.powDefined (I.fn .cot (c + d * x)) n := by tauto
  have hv : I.cos (c + d * x) ≠ 0 := fun h => L.pow.ne_zero _ _ ht (by
      rw [L.fn.cot_eq, h, zero_mul])
  have hp : P.powDefined (a * P.pow (I.fn .cot (c + d * x)) n + b * P.pow (I.fn .csc
      (c + d * x)) n) k := by
    tauto
  have hb₀ : a * P.pow (I.fn .cot (c + d * x)) n + b * P.pow (I.fn .csc (c + d * x)) n =
      I.fn .csc (c + d * x) ^ n * (b + a * I.cos (c + d * x) ^ n) := by
    rw [L.pow.pow_int, L.pow.pow_int, L.fn.cot_eq, L.fn.csc_eq, mul_zpow]
    ring
  rw [hb₀] at hp ⊢
  have h₀ := L.pow.ne_zero _ _ hp
  have hse : I.fn .csc (c + d * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero hs
  have e₁ := L.pow.int_defined _ (n * k) hse
  have e₂ := L.pow.int_defined _ n hv
  have e₃ := L.pow.int_defined _ k (right_ne_zero_of_mul h₀)
  have e₄ := L.pow.pow_int (I.fn .csc (c + d * x)) (n * k)
  rw [Int.cast_mul] at e₁ e₄
  rw [← L.pow.pow_int (I.cos (c + d * x)) n] at e₃ ⊢
  refine ⟨by tauto, ?_⟩
  rw [e₄, L.pow.pow_int _ k, L.pow.pow_int _ k, mul_zpow, zpow_mul]
  ring

theorem rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting.heads rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting.heads], fun E _ => rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting.heads rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting.heads], fun E _ => rubi04_07_05Rule073FunctionTimesPowerOfSumOfCotAndCscRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
