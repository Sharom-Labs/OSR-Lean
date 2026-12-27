module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules003To050AndUnreleasedRules042To057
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

theorem rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.conditions rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.body rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.result rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var
        "r")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m"))
          (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.body rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
    (V' := derivative% {rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts with
      result := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "r")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "r" + -1) = P.pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "r")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "r" + -1) = P.pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") :=
      by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p" + -1) =
      P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") * (env "a" + (env
      "b" * I.ln (env "c" * P.pow x (env "n"))))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.ln lc l6 rfl
  have n6 := lc.ln_ne _ l6
  have a6 := left_ne_zero_of_mul n6
  have b6 := right_ne_zero_of_mul n6
  have d11 : P.powDefined x (env "n") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r11]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m"))
        (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var
          "m")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.conditions rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") :=
      by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p" + -1) =
      P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") * (env "a" + (env
      "b" * I.ln (env "c" * P.pow x (env "n"))))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.ln lc l6 rfl
  have n6 := lc.ln_ne _ l6
  have a6 := left_ne_zero_of_mul n6
  have b6 := right_ne_zero_of_mul n6
  have d11 : P.powDefined x (env "n") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r11]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
