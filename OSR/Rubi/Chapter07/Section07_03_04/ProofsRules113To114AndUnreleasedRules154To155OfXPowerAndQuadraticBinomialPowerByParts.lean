module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules113To114AndUnreleasedRules154To155
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs by parts with any first integral -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.conditions rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.body rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.result rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c")
          (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = 1 + -1 * env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + -1 * env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E)
    (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule113XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
    (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.conditions rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.body rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.result rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 =
      -(1 + -1 * env "c" ^ 2 * x ^ 2) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : 1 + -1 * env "c" ^ 2 * x ^ 2 ≠ 0 := fun h =>
    z0 ((sub_eq_add_neg _ _).trans (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E)
    (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule114XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
    (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.conditions rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.body rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.result rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c")
          (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = 1 + -1 * env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + -1 * env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E)
    (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule154XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
    (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.conditions rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.body rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.result rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 =
      -(1 + -1 * env "c" ^ 2 * x ^ 2) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : 1 + -1 * env "c" ^ 2 * x ^ 2 ≠ 0 := fun h =>
    z0 ((sub_eq_add_neg _ _).trans (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E)
    (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule155XPowerTimesQuadraticBinomialPowerTimesLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
    (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
