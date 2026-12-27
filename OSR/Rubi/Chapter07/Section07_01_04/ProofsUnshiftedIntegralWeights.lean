module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules007To031AndUnreleasedRules028To030
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

/-! # Integration by parts with the unshifted weight -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the original weight and put the inverse-angle derivative inside the second integral. -/
def rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight : CalculusRule :=
  { rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
    id := "integration.rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight"
    conditions := []
    result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
      ("I2", .app2 .mul (.var "I1") (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))]
    description := "Integrate by parts without shifting or factoring the weight" }

/-- No registered heads occur in this rule. -/
def rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight.heads : List HeadSemantics := []

private theorem rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight.conditions rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight.body rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight.result rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight, rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight.heads rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight.heads], fun E _ =>
    rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight.heads rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight.heads], fun E _ =>
    rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsWithUnshiftedIntegralWeight_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
