module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.conditions rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.body rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.result rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var
        "g")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e"))
          (.var "g")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads
      E)⟩

theorem rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.conditions rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.body rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.result rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var
        "g")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e"))
          (.var "g")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads
      E)⟩

theorem rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.conditions rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.body rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.result
        rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.conditions rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.body rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.result
        rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 ((sub_eq_add_neg _ _).trans
      (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.conditions rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.body rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.result
        rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
    (V' := derivative% {rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arctanh (env "c" * x))) (env "p") * (env "a" + (env "b" * I.fn
      .arctanh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l6
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arctanh ic l6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g6 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z6 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.conditions rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.body rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.result
        rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
    (V' := derivative% {rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2
          .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p") := by
      tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p" + -1) = P.pow
      (env "a" + (env "b" * I.fn .arctanh ((env "c" * x)⁻¹))) (env "p") * (env "a" + (env "b" *
      I.fn .arctanh ((env "c" * x)⁻¹)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z6 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l6
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arctanh ic l6 rfl
  have q6 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q6
  have q2 : x ≠ 0 := right_ne_zero_of_mul q6
  have e6 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g6 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z6 ((sub_eq_add_neg _ _).trans
      (e6.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.conditions rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.body rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.result
        rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.conditions rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.body rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.result
        rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 ((sub_eq_add_neg _ _).trans
      (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
