module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules001To020AndUnreleasedRules018To020
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.result rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts.conditions rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts.body rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts.result rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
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

theorem rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts.heads rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts.heads], fun E _ => rubi03_01_03Rule014LinearInLogOfXPowerOverQuadraticBinomialByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.result rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.result
        rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.result
        rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
