module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules013To062AndUnreleasedRules055To060
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Integration by parts without rule-selection tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:13"
  conditions := [] }

def rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.result rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.integrals := by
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
  simp only [rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions, rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:14"
  conditions := [] }

def rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.result rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.integrals := by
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
  simp only [rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions, rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:53"
  conditions := [] }

def rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.result rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.integrals := by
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
  simp only [rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions, rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_04Rule053XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:54"
  conditions := [] }

def rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.result rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.integrals := by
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
  simp only [rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions, rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_04Rule054XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
