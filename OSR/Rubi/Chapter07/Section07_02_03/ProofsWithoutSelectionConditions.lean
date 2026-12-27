module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_03.StatedRules007To021AndUnreleasedRules022To023
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 7.2.3 #7 and #21 and the unreleased rules #22 and #23 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.2.3 #7, without its selection tests: no condition is left. -/
def rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByParts with
  id := rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.2.3 #7, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByParts.heads

theorem rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.result rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
      (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_03Rule007QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.2.3 #21, without its selection tests: no condition is left. -/
def rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByParts with
  id := rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.2.3 #21, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByParts.heads

theorem rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.result rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_03Rule021QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.2.3 #22, without its selection tests: no condition is left. -/
def rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByParts with
  id := rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.2.3 #22, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByParts.heads

theorem rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.result
        rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_03UnreleasedRule022QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.2.3 #23, without its selection tests: no condition is left. -/
def rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions : CalculusRule := { rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByParts with
  id := rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.2.3 #23, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByParts.heads

theorem rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.conditions rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.body rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.result
        rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions, rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions.heads, rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_03UnreleasedRule023QuadraticBinomialPowerTimesLinearInArccoshByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
