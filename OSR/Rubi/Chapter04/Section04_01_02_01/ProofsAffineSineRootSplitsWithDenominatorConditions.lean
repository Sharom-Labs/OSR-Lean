module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Partial fractions for a sine square root and a linear sine denominator -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The partial-fraction split with only its written coefficient denominator. -/
def rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion with
  id := "integration.rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:47"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

theorem rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions.conditions rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions.body rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions.result rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions, rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion, Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression, variableExpression, integerExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, h0⟩ := hF
  obtain ⟨S0, D0⟩ := mul_ne_zero_iff.1 h0
  have hS := L.root_sq _ hr
  generalize I.root (a + b * I.sin (e + f * x)) 2 = S at *
  generalize I.sin (e + f * x) = s at *
  have hN := hc
  refine ⟨by tauto, ?_⟩
  obtain ⟨N, hd⟩ : ∃ N, N = b * c + -1 * a * d := ⟨_, rfl⟩
  rw [← hd] at hN ⊢
  field_simp
  exact ⟨⟨hN, hN⟩, by linear_combination -d * hS - hd⟩

theorem rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions_holds_real : rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions_holds_complex : rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansionDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
