module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules009To054AndUnreleasedRules041To054
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts.conditions rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts.body rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts.result
        rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsin (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => by tauto)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsin ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts.heads rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts.heads rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_05UnreleasedRule051TwoLinearPowersTimesLinearInArcsinByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts.conditions rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts.body rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts.result
        rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccos (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccos ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts.heads rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts.heads rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_05UnreleasedRule052TwoLinearPowersTimesLinearInArccosByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts.conditions rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts.body rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts.result
        rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsin (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => by tauto)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsin ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts.heads rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts.heads rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_05UnreleasedRule053FunctionTimesLinearInArcsinByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts.conditions rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts.body rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts.result
        rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccos (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccos ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts.heads rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts.heads rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_05UnreleasedRule054FunctionTimesLinearInArccosByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
