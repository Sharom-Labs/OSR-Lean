module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.conditions rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.body rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.result rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.conditions rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.body rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.result rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.heads rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.heads rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.conditions rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.body rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.result rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
    (V' := derivative% {rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "p")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.conditions rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.body rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.result rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
    (V' := derivative% {rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2
          .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "p")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.conditions rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.body rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.result rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.heads rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.heads rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.conditions rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.body rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.result rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.heads rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.heads rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule050QuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.conditions rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.body rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.result rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E)⟩

theorem rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.conditions rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.body rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.result rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E)⟩

theorem rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
