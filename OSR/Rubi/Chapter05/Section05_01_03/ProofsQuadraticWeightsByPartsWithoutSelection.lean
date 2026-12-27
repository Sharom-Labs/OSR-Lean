module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules007To026AndUnreleasedRules027To030
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Integration by parts with inverse sine and cosine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:7"
  conditions := [] }

def rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.result rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions, rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:8"
  conditions := [] }

def rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.result rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions, rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:25"
  conditions := [] }

def rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.result rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.integrals :=
  rubi05_01_03Rule007QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws L ic

theorem rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03Rule025QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n.m:26"
  conditions := [] }

def rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.result rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.integrals :=
  rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws L ic

theorem rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03Rule026QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:27"
  conditions := [] }

def rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.result
        rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions, rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:28"
  conditions := [] }

def rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.result
        rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.integrals :=
  rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws L ic

theorem rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03UnreleasedRule028QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:29"
  conditions := [] }

def rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.result
        rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.integrals :=
  rubi05_01_03UnreleasedRule027QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws L ic

theorem rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03UnreleasedRule029QuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.3 (d+e x^2)^p (a+b arcsin(c x))^n:30"
  conditions := [] }

def rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.result
        rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.integrals :=
  rubi05_01_03Rule008QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws L ic

theorem rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_01_03UnreleasedRule030QuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
