module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules010To051AndUnreleasedRules047To050
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 7.2.4 #10 and #51 and the unreleased rules #47 and #50 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.2.4 #10, without its selection tests: no condition is left. -/
def rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
  id := rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.2.4 #10, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads

theorem rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.result rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04Rule010XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.2.4 #51, without its selection tests: no condition is left. -/
def rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
  id := rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.2.4 #51, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads

theorem rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.result rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04Rule051XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.2.4 #47, without its selection tests: no condition is left. -/
def rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
  id := rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.2.4 #47, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads

theorem rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.result
        rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04UnreleasedRule047XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.2.4 #50, without its selection tests: no condition is left. -/
def rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
  id := rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.2.4 #50, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads

theorem rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.result
        rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04UnreleasedRule050XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
