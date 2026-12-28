module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules001To022WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules007To074AndVersion4_16Rules065To116
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Removing constant and unchanged quadratic factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A constant quadratic can leave the integral for any defined power. -/
def rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder : CalculusRule := { rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase with
  id := "integration.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:1"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.var "c") (.int 0)] }

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.conditions
      rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.body rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.result
      rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder, rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCase, Toolkit.powerMOfLinearDE, Toolkit.aPowerP,
    Toolkit.powerPOfQuadraticABC, Toolkit.linearExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨h0, rfl⟩ := hcs
  obtain rfl : b = 0 := by simpa using h0
  simp only [zero_mul, add_zero] at hF ⊢
  refine ⟨hF.1, fun Φ hΦ => ⟨hF.2.self_of_nhds, ?_⟩⟩
  simpa only [mul_comm] using hΦ.const_mul (P.pow a p)

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_real : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_complex : rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewritingConstantCaseAtAnyOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex


/-- The result leaves the same integral unevaluated. -/
def rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors : CalculusRule := { rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated with
  id := "integration.rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:74"
  conditions := [] }

theorem rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors.conditions rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors.body rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors.result rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors, rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H7, H8⟩ := hF
  exact ⟨H7, H8⟩

noncomputable def rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.heads

theorem rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors.heads rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors.heads, rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.heads], fun E _ => rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors.heads rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors.heads, rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluated.heads], fun E _ => rubi01_02_01_02Version4_16Rule074LinearPowerOverQuadraticUnevaluatedWithoutSelectors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The result leaves the same integral unevaluated. -/
def rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors : CalculusRule := { rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated with
  id := "integration.rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:75"
  conditions := [] }

theorem rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors.conditions rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors.body rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors.result rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors, rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c at *
  obtain ⟨H6, H7⟩ := hF
  exact ⟨H6, H7⟩

noncomputable def rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.heads

theorem rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors.heads rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors.heads, rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.heads], fun E _ => rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors.heads rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors.heads, rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluated.heads], fun E _ => rubi01_02_01_02Version4_16Rule075LinearPowerOverQuadraticBinomialUnevaluatedWithoutSelectors_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩


end OSR.Rubi
