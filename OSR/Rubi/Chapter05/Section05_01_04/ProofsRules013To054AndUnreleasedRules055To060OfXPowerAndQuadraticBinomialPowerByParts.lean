module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules013To062AndUnreleasedRules055To060
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.conditions rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.body rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.result rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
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

theorem rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.conditions rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.body rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.result rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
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

theorem rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.conditions rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.body rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.result rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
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

theorem rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.conditions rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.body rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.result rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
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

theorem rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.conditions rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.body rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.result
        rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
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

theorem rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_04UnreleasedRule055XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.conditions rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.body rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.result
        rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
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

theorem rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_04UnreleasedRule056XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.conditions rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.body rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.result
        rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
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

theorem rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts.heads], fun E _ => rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.conditions rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.body rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.result
        rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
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

theorem rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts.heads], fun E _ => rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
