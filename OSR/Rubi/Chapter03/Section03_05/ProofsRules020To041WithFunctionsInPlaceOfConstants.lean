module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.ProofsRules004To029OfProductOfXAndSumOfXPowerAndLogOfXPower
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To041WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.ArbitraryFunctions
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 3.5: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealFormFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealFormFunctionVariables.heads rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealFormFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["u"]) (by decide) {} rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionRealForm_holds_real.off_all_cuts_real

theorem rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionFunctionVariables.heads
    rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReductionFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["u"]) (by decide) {} rubi03_05Rule025SumOfXPowerAndFunctionOverProductOfXAndSumOfXPowerAndLogOfXPowerReduction_holds_off_all_cuts

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) (X : PowEqExpMulLnLaw I P)
    (hd : ∀ u q : 𝕜, I.lnDefined u → P.powDefined u q) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables.conditions
      (.pow (.var "f") (.app2 .mul (.var "a") (.app1 .ln (.var "u"))))
      rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables.result
      [("I1", .pow (.var "u") (.app2 .mul (.var "a") (.app1 .ln (.var "f"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "a" = a, env "u" = u at *
  refine ⟨⟨hc, hd _ _ hF.1⟩, ?_⟩
  rw [X _ _ hc, X _ _ hF.1]
  congr 1
  ring

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables.heads
    rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u"]) (F := .pow (.var "f")
      (.app2 .mul (.var "a") (.app1 .ln (.var "u"))))
    (ints := [("I1", .pow (.var "u") (.app2 .mul (.var "a") (.app1 .ln (.var "f"))))])
    (by decide) (by decide) {} fun E => rubi03_05Rule041ExpOfLogOfFunctionRewritingFunctionVariables_constants (.realWithHeads E) PowEqExpMulLnLaw.real
        fun _ _ h => .inl h

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P)
    (X : PowEqExpMulLnLaw I P)
    (h0 : ∀ u : 𝕜, I.lnDefined u → u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables.conditions
      (.pow (.var "f") (.app2 .mul (.var "a") (.app1 .ln (.var "u"))))
      rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables.result
      [("I1", .pow (.var "u") (.app2 .mul (.var "a") (.app1 .ln (.var "f"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "a" = a, env "u" = u at *
  obtain ⟨hf, -, k, hk⟩ := hc
  refine ⟨⟨hf, hk ▸ L.pow.int_defined u k (h0 u hF.1)⟩, ?_⟩
  rw [X _ _ hf, X _ _ hF.1]
  congr 1
  ring

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables.heads rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables
    .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["a"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u"]) (F := .pow (.var "f")
      (.app2 .mul (.var "a") (.app1 .ln (.var "u"))))
    (ints := [("I1", .pow (.var "u") (.app2 .mul (.var "a") (.app1 .ln (.var "f"))))])
    (by decide) (by decide) {} fun E => rubi03_05Rule041ExpOfLogOfFunctionRewritingIntegerExponentFunctionVariables_constants
        (.complexWithHeads E) PowEqExpMulLnLaw.complex fun _ h => h

theorem rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables.heads
    rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables.heads
    rubi03_05Rule020FunctionTimesLogOfSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
