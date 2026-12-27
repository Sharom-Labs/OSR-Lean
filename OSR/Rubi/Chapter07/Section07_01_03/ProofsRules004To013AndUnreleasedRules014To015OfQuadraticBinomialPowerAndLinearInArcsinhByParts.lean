module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules004To013AndUnreleasedRules014To015
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.3: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.conditions rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.body rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.result rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03Rule004QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.conditions rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.body rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.result rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03Rule013QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.conditions rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.body rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.result
        rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03UnreleasedRule014QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.conditions rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.body rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.result
        rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_03UnreleasedRule015QuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
