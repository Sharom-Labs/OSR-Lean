module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules007To031AndUnreleasedRules028To030
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 7.1.4 #7 and #27 and the unreleased rules #28 and #30 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.1.4 #7, without its selection tests: no condition is left. -/
def rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
  id := rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.1.4 #7, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.1.4 #27, without its selection tests: no condition is left. -/
def rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
  id := rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.1.4 #27, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04Rule027XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.1.4 #28, without its selection tests: no condition is left. -/
def rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
  id := rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.1.4 #28, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result
        rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04UnreleasedRule028XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.1.4 #30, without its selection tests: no condition is left. -/
def rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
  id := rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.1.4 #30, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads

theorem rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.conditions rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.body rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.result
        rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions, rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions.heads, rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04UnreleasedRule030XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
