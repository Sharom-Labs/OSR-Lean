module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules010To051AndUnreleasedRules047To050
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

/-! # Integration by parts with the unshifted weight -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the original weight and put the inverse-angle derivative inside the second integral. -/
def rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight : CalculusRule :=
  { rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
    id := "integration.rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight"
    conditions := []
    result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
      ("I2", .app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1))))]
    description := "Integrate by parts without shifting or factoring the weight" }

/-- No registered heads occur in this rule. -/
def rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads : List HeadSemantics := []

private theorem rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.conditions rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.body rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.result rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight, rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1

theorem rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads], fun E _ =>
    rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads], fun E _ =>
    rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

/-- Keep the original weight and put the inverse-angle derivative inside the second integral. -/
def rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight : CalculusRule :=
  { rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts with
    id := "integration.rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight"
    conditions := []
    result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p")))),
      ("I2", .app2 .mul (.var "I1") (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1))))]
    description := "Integrate by parts without shifting or factoring the weight" }

/-- No registered heads occur in this rule. -/
def rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads : List HeadSemantics := []

private theorem rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.conditions rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.body rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.result rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight, rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1

theorem rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads], fun E _ =>
    rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight.heads], fun E _ =>
    rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsWithUnshiftedIntegralWeight_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
