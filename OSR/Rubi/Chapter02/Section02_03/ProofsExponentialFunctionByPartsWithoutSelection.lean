module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules002To107AndUnreleasedRule094AndVersion4_16Rules002To003
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Exponential identities with their value conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed identity without its rule-selection tests. -/
def rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection : CalculusRule := { rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts with
  id := "integration.rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection"
  conditions := [] }

noncomputable def rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.heads : List HeadSemantics := []

theorem rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.conditions rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.body rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.result rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.var "x") (.var "m")))
    (V' := derivative% {rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection with
      result := (.pow (.var "x") (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
    (T' := derivative% {rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection, rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, one_mul, mul_one, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers] at hF hN hz ⊢
  have d0 : P.powDefined x (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1

theorem rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.heads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.heads], fun E _ => rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection_holds_of_laws (.realWithHeads E) ⟩

theorem rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.heads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.heads], fun E _ => rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection_holds_of_laws (.complexWithHeads E) ⟩

theorem rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection.heads rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection .complex :=
  holdsForAllExponentsWithHeads_of_turned (by decide) rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection_holds_off_all_cuts.1
    (fun h => absurd rfl h) (.inl rfl) fun E _ δ h0 h1 =>
      rubi02_03Rule075XPowerOverLinearInExpAndExpOfFunctionByPartsWithoutSelection_holds_of_laws (InterpretationLaws.turned_of_pos E h0 h1)

end OSR.Rubi
