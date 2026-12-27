module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.result rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.result rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.result rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.conditions rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.body rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.result rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads], fun E _ => rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.result rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.result
        rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.result
        rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.conditions rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.body rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.result
        rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads], fun E _ => rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
