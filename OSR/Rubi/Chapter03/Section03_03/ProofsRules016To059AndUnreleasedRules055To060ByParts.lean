module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060
public import OSR.Rubi.Chapter03.Section03_03.StatedRules030To059AndUnreleasedRule061
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts.conditions rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts.body rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts.result rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var
      "n")))))))
    (V' := derivative% {rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "e")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * x)) (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * x)) (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * x)) (env "n" + -1) = P.pow (env "d" + (env "e" * x)) (env
      "n") * (env "d" + (env "e" * x))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts.heads rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts.heads], fun E _ => rubi03_03Rule016LinearInLogOfLinearPowerOverSqrtQuadraticBinomialByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.conditions rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.body rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.result rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var
      "n")))))))
    (V' := derivative% {rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * x)) (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * x)) (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * x)) (env "n" + -1) = P.pow (env "d" + (env "e" * x)) (env
      "n") * (env "d" + (env "e" * x))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.conditions rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.body rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.result rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))
    (V' := derivative% {rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
      result := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
    (T' := derivative% {rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "m")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "m") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.conditions rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.body rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.result rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))
    (V' := derivative% {rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
      result := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
    (T' := derivative% {rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "m")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "m") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.conditions rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.body rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.result
        rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var
      "n")))))))
    (V' := derivative% {rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "e")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * x)) (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * x)) (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * x)) (env "n" + -1) = P.pow (env "d" + (env "e" * x)) (env
      "n") * (env "d" + (env "e" * x))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.conditions rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.body rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.result
        rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))
    (V' := derivative% {rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
      result := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
    (T' := derivative% {rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "m")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "m") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.conditions rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.body rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.result
        rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))
    (V' := derivative% {rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
      result := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
    (T' := derivative% {rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "m")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "m") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.conditions rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.body rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.result rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var
      "n")))))))
    (V' := derivative% {rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * x)) (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * x)) (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * x)) (env "n" + -1) = P.pow (env "d" + (env "e" * x)) (env
      "n") * (env "d" + (env "e" * x))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.heads rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts.heads, Heads.isPolynomial], fun E _ => rubi03_03Rule059PolynomialTimesFunctionOfLinearTimesLinearInLogOfLinearPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
