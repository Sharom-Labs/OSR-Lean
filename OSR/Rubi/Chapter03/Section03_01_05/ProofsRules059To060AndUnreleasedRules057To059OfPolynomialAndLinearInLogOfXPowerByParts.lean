module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules003To050AndUnreleasedRules042To057
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules029To060AndUnreleasedRules058To059
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m"))
        (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var
          "m")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "d" * P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "e" + (env "f" * P.pow x (env "m"))) (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r" + -1) = P.pow (env "e" + (env
      "f" * P.pow x (env "m"))) (env "r") * (env "e" + (env "f" * P.pow x (env "m")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "m") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.conditions rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.body rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.result rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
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

theorem rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads, Heads.isPolynomial], fun E _ => rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.conditions rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.body rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.result rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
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

theorem rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads, Heads.isPolynomial], fun E _ => rubi03_01_05Rule060PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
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

theorem rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads, Heads.isPolynomial], fun E _ => rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads
      E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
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

theorem rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts.heads, Heads.isPolynomial], fun E _ => rubi03_01_05UnreleasedRule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads
      E) (LogDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
