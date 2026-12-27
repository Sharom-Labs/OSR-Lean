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

theorem rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.conditions rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.body rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.result
        rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.conditions rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.body rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.result
        rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.conditions rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.body rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.result
        rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var
        "g")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e"))
          (.var "g")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.conditions rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.body rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.result
        rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var
        "g")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e"))
          (.var "g")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
