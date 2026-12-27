module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts.conditions rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts.body rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts.result rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts.heads rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts.heads], fun E _ => rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads
      E)⟩

theorem rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts.conditions rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts.body rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts.result rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + (env "c" * x)⁻¹ ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 ((e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts.heads rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts.heads], fun E _ => rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads
      E)⟩

theorem rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts.conditions rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts.body rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts.result rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts.heads rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts.heads], fun E _ => rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts_holds_of_laws (.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts.conditions rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts.body rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts.result rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + (env "c" * x)⁻¹ ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 ((e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts.heads rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts.heads], fun E _ => rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts_holds_of_laws (.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.conditions rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.body rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.result rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads], fun E _ => rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts_holds_of_laws (.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.conditions rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.body rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.result rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + (env "c" * x)⁻¹ ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 ((e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads], fun E _ => rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts_holds_of_laws (.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
