module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules013To062AndUnreleasedRules055To060
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Inverse-angle products by direct integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Use the inverse-angle derivative directly in the parts formula. -/
def rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection : CalculusRule := { rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:15"
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  conditions := [] }

def rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads : List HeadSemantics := []

theorem rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.conditions rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.body rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.result
        rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection, rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads], fun E _ => rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads], fun E _ => rubi05_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Use the inverse-angle derivative directly in the parts formula. -/
def rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection : CalculusRule := { rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:16"
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  conditions := [] }

def rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads : List HeadSemantics := []

theorem rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.conditions rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.body rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.result
        rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection, rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads], fun E _ => rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads], fun E _ => rubi05_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Use the inverse-angle derivative directly in the parts formula. -/
def rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection : CalculusRule := { rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:59"
  conditions := [] }

def rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads : List HeadSemantics := []

theorem rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.conditions rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.body rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.result
        rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection, rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads], fun E _ => rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection.heads], fun E _ => rubi05_01_04UnreleasedRule059XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelection_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Use the inverse-angle derivative directly in the parts formula. -/
def rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection : CalculusRule := { rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:60"
  conditions := [] }

def rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads : List HeadSemantics := []

theorem rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.conditions rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.body rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.result
        rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection, rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads], fun E _ => rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection.heads], fun E _ => rubi05_01_04UnreleasedRule060XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelection_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
