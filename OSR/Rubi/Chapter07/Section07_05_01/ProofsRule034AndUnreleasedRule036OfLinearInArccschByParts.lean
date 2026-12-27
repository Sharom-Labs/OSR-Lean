module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules015To034AndUnreleasedRules031To036
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_05_01Rule034FunctionTimesLinearInArccschByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_01Rule034FunctionTimesLinearInArccschByParts.conditions rubi07_05_01Rule034FunctionTimesLinearInArccschByParts.body rubi07_05_01Rule034FunctionTimesLinearInArccschByParts.result rubi07_05_01Rule034FunctionTimesLinearInArccschByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_05_01Rule034FunctionTimesLinearInArccschByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2")))
    (T' := derivative% {rubi07_05_01Rule034FunctionTimesLinearInArccschByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_05_01Rule034FunctionTimesLinearInArccschByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 := ic.arcsinh_root _ l0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)⁻¹) := by ring
  rw [e0] at z0
  have g2 := ic.root_ne_zero z0.1 z0.2
  have g3 := z0.1
  have g4 := z0.2
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_05_01Rule034FunctionTimesLinearInArccschByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule034FunctionTimesLinearInArccschByParts.heads rubi07_05_01Rule034FunctionTimesLinearInArccschByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule034FunctionTimesLinearInArccschByParts.heads], fun E _ => rubi07_05_01Rule034FunctionTimesLinearInArccschByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_05_01Rule034FunctionTimesLinearInArccschByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule034FunctionTimesLinearInArccschByParts.heads rubi07_05_01Rule034FunctionTimesLinearInArccschByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule034FunctionTimesLinearInArccschByParts.heads], fun E _ => rubi07_05_01Rule034FunctionTimesLinearInArccschByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts.conditions rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts.body rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts.result
        rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2")))
    (T' := derivative% {rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have z0 := ic.arcsinh_root _ l0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)⁻¹) := by ring
  rw [e0] at z0
  have g2 := ic.root_ne_zero z0.1 z0.2
  have g3 := z0.1
  have g4 := z0.2
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts.heads rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts.heads], fun E _ => rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts.heads rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts.heads], fun E _ => rubi07_05_01UnreleasedRule036FunctionTimesLinearInArccschByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
