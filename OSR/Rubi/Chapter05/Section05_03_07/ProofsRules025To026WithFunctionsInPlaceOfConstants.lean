module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules025To026ByExpansion
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules025To026WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.ArbitraryFunctions
public import OSR.Toolkit.LinearCombinationArctan
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 5.3.7: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_constants_of_arctanLaws [CharZero 𝕜] (L : ArctanLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.conditions
      (.app2 .mul (.var "u") (.app1 .arctan (.app2 .add (.var "v")
          (.app2 .mul (.var "s") (.app2 .root (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))
          (.int 2))))))
      rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.result
      [("I1", .var "u"), ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v")))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "s" = s, env "u" = u, env "v" = v at *
  refine ⟨(L.half v s hc).1, ?_⟩
  rw [(L.half v s hc).2]
  ring

theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.heads
    rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul (.var "u")
      (.app1 .arctan (.app2 .add (.var "v") (.app2 .mul (.var "s")
      (.app2 .root (.app2 .add (.pow (.var "v") (.int 2)) (.int 1)) (.int 2))))))
    (ints := [("I1", .var "u"), ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v")))])
    (by decide) (by decide) {} fun E => rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_constants_of_arctanLaws
        ({ InterpretationLaws.realWithHeads E with half := ArctanLaws.real.half, half_inv := ArctanLaws.real.half_inv
        })

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_reductionHoldsForAllExponents_complex_for_constants (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
        rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.conditions
      (.app2 .mul (.var "u") (.app1 .arctan (.app2 .add (.var "v")
          (.app2 .mul (.var "s") (.app2 .root (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))
          (.int 2))))))
      rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.result
      [("I1", .var "u"), ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v")))] := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "s" = s, env "u" = u, env "v" = v at *
  obtain ⟨hr, hA⟩ := hF
  obtain ⟨h1, h2, -⟩ := Section05_03_07.arctan_add_sign_mul_sqrt_complex hc hr fun h0 => by
    have h4 : FieldInterpretation.complex.root (v ^ 2 + 1) 2 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 ((InterpretationLaws.complex.root_sq _ hr).trans h0)
    change FieldInterpretation.complex.arctanDefined (v + s * FieldInterpretation.complex.root (v ^ 2 + 1) 2) at hA
    rw [h4, mul_zero, add_zero] at hA
    exact Complex.slitPlane_ne_zero hA (by linear_combination h0)
  refine ⟨h1, ?_⟩
  simp only [FieldInterpretation.withHeadInterpretation]
  rw [h2]
  ring

theorem rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.heads
    rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul (.var "u")
      (.app1 .arctan (.app2 .add (.var "v") (.app2 .mul (.var "s")
      (.app2 .root (.app2 .add (.pow (.var "v") (.int 2)) (.int 1)) (.int 2))))))
    (ints := [("I1", .var "u"), ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v")))])
    (by decide) (by decide) {} fun E => rubi05_03_07Rule025FunctionTimesArctanOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_reductionHoldsForAllExponents_complex_for_constants E

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_constants_of_arctanLaws [CharZero 𝕜] (L : ArctanLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.conditions
      (.app2 .mul (.var "u") (.app1 .arctan (.pow (.app2 .add (.var "v")
          (.app2 .mul (.var "s") (.app2 .root (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))
          (.int 2)))) (.int (-1)))))
      rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.result
      [("I1", .var "u"), ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v")))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "s" = s, env "u" = u, env "v" = v at *
  refine ⟨(L.half v s hc).1, ?_⟩
  rw [L.half_inv v s hc]
  ring

theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.heads
    rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul (.var "u")
      (.app1 .arctan (.pow (.app2 .add (.var "v") (.app2 .mul (.var "s")
      (.app2 .root (.app2 .add (.pow (.var "v") (.int 2)) (.int 1)) (.int 2)))) (.int (-1)))))
    (ints := [("I1", .var "u"), ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v")))])
    (by decide) (by decide) {} fun E => rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_constants_of_arctanLaws
        ({ InterpretationLaws.realWithHeads E with half := ArctanLaws.real.half, half_inv := ArctanLaws.real.half_inv
        })

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_reductionHoldsForAllExponents_complex_for_constants (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
        rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.conditions
      (.app2 .mul (.var "u") (.app1 .arctan (.pow (.app2 .add (.var "v")
          (.app2 .mul (.var "s") (.app2 .root (.app2 .add (.pow (.var "v") (.int 2)) (.int 1))
          (.int 2)))) (.int (-1)))))
      rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.result
      [("I1", .var "u"), ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v")))] := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "s" = s, env "u" = u, env "v" = v at *
  obtain ⟨⟨hr, hz⟩, hA⟩ := hF
  obtain ⟨h1, -, h2⟩ := Section05_03_07.arctan_add_sign_mul_sqrt_complex hc hr fun h0 => by
    have h4 : FieldInterpretation.complex.root (v ^ 2 + 1) 2 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 ((InterpretationLaws.complex.root_sq _ hr).trans h0)
    change FieldInterpretation.complex.arctanDefined (v + s * FieldInterpretation.complex.root (v ^ 2 + 1) 2)⁻¹ at hA
    rw [h4, mul_zero, add_zero] at hA
    have h5 : v⁻¹ ^ 2 = -1 := by
      rw [inv_pow, show v ^ 2 = -1 by linear_combination h0, inv_neg, inv_one]
    exact Complex.slitPlane_ne_zero hA (by linear_combination h5)
  refine ⟨h1, ?_⟩
  simp only [FieldInterpretation.withHeadInterpretation]
  rw [h2]
  ring

theorem rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables.heads
    rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul (.var "u")
      (.app1 .arctan (.pow (.app2 .add (.var "v") (.app2 .mul (.var "s")
      (.app2 .root (.app2 .add (.pow (.var "v") (.int 2)) (.int 1)) (.int 2)))) (.int (-1)))))
    (ints := [("I1", .var "u"), ("I2", .app2 .mul (.var "u") (.app1 .arctan (.var "v")))])
    (by decide) (by decide) {} fun E => rubi05_03_07Rule026FunctionTimesArccotOfLinearInFunctionAndSqrtFunctionExpansionFunctionVariables_reductionHoldsForAllExponents_complex_for_constants E

end OSR.Rubi
