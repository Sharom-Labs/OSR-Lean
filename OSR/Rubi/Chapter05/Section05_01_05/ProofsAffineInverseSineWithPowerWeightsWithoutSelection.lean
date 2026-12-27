module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules009To054AndUnreleasedRules041To054
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Integration by parts without rule-selection tests -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:23"
  conditions := [] }

def rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.result rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions, rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule023LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:24"
  conditions := [] }

def rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.result rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions, rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule024LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:45"
  conditions := [] }

def rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions.result rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions, rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule045TwoLinearPowersTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByParts with
  id := "integration.rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:46"
  conditions := [] }

def rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions.result rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions, rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule046TwoLinearPowersTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end
