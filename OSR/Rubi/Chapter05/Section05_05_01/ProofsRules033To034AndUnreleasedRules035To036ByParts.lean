module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules011To034AndUnreleasedRules031To036
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts.conditions rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts.body rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts.result rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int
        (-1)))) (.var "I2"))))
    (T' := derivative% {rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int
          (-1)))) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccos ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have a0 : ∀ᶠ v in 𝓝 x, I.fnDefined .arcsin (env "c" * v)⁻¹ := hN.mono fun v hv => (ic.arccos_iff
      _).1 (by tauto)
  have b0 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (env "c")).fun_inv (by simpa using q0)
  have z0 := ic.arcsin_ne _ _ x a0 b0
    (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have g3 := ic.arcsin_root _ a0.self_of_nhds
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = (1 + ((-1) * (env "c" ^ 2 * x ^ 2)⁻¹)) := by ring
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccos ic l0 z0 rfl
  rw [sub_eq_add_neg, e0] at g3 z0
  have g2 := ic.root_ne_zero g3 z0
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts.heads rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts.heads], fun E _ => rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts.heads rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts.heads], fun E _ => rubi05_05_01Rule033FunctionTimesLinearInArcsecByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_05_01Rule034FunctionTimesLinearInArccscByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_01Rule034FunctionTimesLinearInArccscByParts.conditions rubi05_05_01Rule034FunctionTimesLinearInArccscByParts.body rubi05_05_01Rule034FunctionTimesLinearInArccscByParts.result rubi05_05_01Rule034FunctionTimesLinearInArccscByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_05_01Rule034FunctionTimesLinearInArccscByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2")))
    (T' := derivative% {rubi05_05_01Rule034FunctionTimesLinearInArccscByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_05_01Rule034FunctionTimesLinearInArccscByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsin ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have a0 : ∀ᶠ v in 𝓝 x, I.fnDefined .arcsin (env "c" * v)⁻¹ := hN.mono fun v hv => by tauto
  have b0 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (env "c")).fun_inv (by simpa using q0)
  have z0 := ic.arcsin_ne _ _ x a0 b0
    (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have g3 := ic.arcsin_root _ a0.self_of_nhds
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = (1 + ((-1) * (env "c" ^ 2 * x ^ 2)⁻¹)) := by ring
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsin ic l0 z0 rfl
  rw [sub_eq_add_neg, e0] at g3 z0
  have g2 := ic.root_ne_zero g3 z0
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_05_01Rule034FunctionTimesLinearInArccscByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule034FunctionTimesLinearInArccscByParts.heads rubi05_05_01Rule034FunctionTimesLinearInArccscByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule034FunctionTimesLinearInArccscByParts.heads], fun E _ => rubi05_05_01Rule034FunctionTimesLinearInArccscByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_05_01Rule034FunctionTimesLinearInArccscByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule034FunctionTimesLinearInArccscByParts.heads rubi05_05_01Rule034FunctionTimesLinearInArccscByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule034FunctionTimesLinearInArccscByParts.heads], fun E _ => rubi05_05_01Rule034FunctionTimesLinearInArccscByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts.conditions rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts.body rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts.result
        rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int
        (-1)))) (.var "I2")))
    (T' := derivative% {rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int
          (-1)))) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccos ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have a0 : ∀ᶠ v in 𝓝 x, I.fnDefined .arcsin (env "c" * v)⁻¹ := hN.mono fun v hv => (ic.arccos_iff
      _).1 (by tauto)
  have b0 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (env "c")).fun_inv (by simpa using q0)
  have z0 := ic.arcsin_ne _ _ x a0 b0
    (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have g3 := ic.arcsin_root _ a0.self_of_nhds
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = (1 + ((-1) * (env "c" ^ 2 * x ^ 2)⁻¹)) := by ring
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccos ic l0 z0 rfl
  rw [sub_eq_add_neg, e0] at g3 z0
  have g2 := ic.root_ne_zero g3 z0
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts.heads rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts.heads], fun E _ => rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts.heads rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts.heads], fun E _ => rubi05_05_01UnreleasedRule035FunctionTimesLinearInArcsecByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts.conditions rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts.body rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts.result
        rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2")))
    (T' := derivative% {rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsin ((env "c" * x)⁻¹) := by tauto
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have a0 : ∀ᶠ v in 𝓝 x, I.fnDefined .arcsin (env "c" * v)⁻¹ := hN.mono fun v hv => by tauto
  have b0 : HasDerivAt (fun v => (env "c" * v)⁻¹) (-env "c" / (env "c" * x) ^ 2) x := by
    simpa using ((hasDerivAt_id x).const_mul (env "c")).fun_inv (by simpa using q0)
  have z0 := ic.arcsin_ne _ _ x a0 b0
    (div_ne_zero (neg_ne_zero.2 q1) (pow_ne_zero 2 q0))
  have g3 := ic.arcsin_root _ a0.self_of_nhds
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = (1 + ((-1) * (env "c" ^ 2 * x ^ 2)⁻¹)) := by ring
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsin ic l0 z0 rfl
  rw [sub_eq_add_neg, e0] at g3 z0
  have g2 := ic.root_ne_zero g3 z0
  have g9 := mul_ne_zero (pow_ne_zero 2 q2) g2
  have g10 := mul_ne_zero (pow_ne_zero 2 q1) (pow_ne_zero 2 q2)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts.heads rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts.heads], fun E _ => rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts.heads rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts.heads], fun E _ => rubi05_05_01UnreleasedRule036FunctionTimesLinearInArccscByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
