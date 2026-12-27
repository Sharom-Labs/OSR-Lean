module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules051To100WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.NoInstance
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter04.Section04_07_09.ProofsLinearRewrites
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules099To100OfTwoCotsAndOfLinearInCosAndSinOfFunction
import OSR.Toolkit.ArbitraryFunctions
import OSR.Toolkit.RewrittenFunctions
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 4.7.9: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .sin (.var "v")) (.var "p")))
          (.pow (.app1 .sin (.var "v")) (.var "q")))
      rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.var "u") (.pow (.app1 .sin (.var "v"))
          (.app2 .add (.var "p") (.var "q"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v at *
  have p := L.pow_eq_of_two_exponent_integer_shift (v := I.sin v) (e := p + q) (r := P.pow (I.sin v) p * P.pow (I.sin v) q)
    1 1 0 hF.1 hF.2 rfl (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  rw [p.2]
  exact ⟨p.1, by ring⟩

theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .sin (.var "v")) (.var "p")))
      (.pow (.app1 .sin (.var "v")) (.var "q")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .sin (.var "v"))
        (.app2 .add (.var "p") (.var "q"))))])
    (by decide) (by decide) {} fun E => rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .sin (.var "v")) (.var "p")))
      (.pow (.app1 .sin (.var "v")) (.var "q")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .sin (.var "v"))
        (.app2 .add (.var "p") (.var "q"))))])
    (by decide) (by decide) {} fun E => rubi04_07_09Rule053FunctionTimesTwoPowersOfSinOfFunctionRewritingFunctionVariables_constants (.complexWithHeads E)

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .cos (.var "v")) (.var "p")))
          (.pow (.app1 .cos (.var "v")) (.var "q")))
      rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.var "u") (.pow (.app1 .cos (.var "v"))
          (.app2 .add (.var "p") (.var "q"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v at *
  have p := L.pow_eq_of_two_exponent_integer_shift (v := I.cos v) (e := p + q) (r := P.pow (I.cos v) p * P.pow (I.cos v) q)
    1 1 0 hF.1 hF.2 rfl (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  rw [p.2]
  exact ⟨p.1, by ring⟩

theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .cos (.var "v")) (.var "p")))
      (.pow (.app1 .cos (.var "v")) (.var "q")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .cos (.var "v"))
        (.app2 .add (.var "p") (.var "q"))))])
    (by decide) (by decide) {} fun E => rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .cos (.var "v")) (.var "p")))
      (.pow (.app1 .cos (.var "v")) (.var "q")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .cos (.var "v"))
        (.app2 .add (.var "p") (.var "q"))))])
    (by decide) (by decide) {} fun E => rubi04_07_09Rule054FunctionTimesTwoPowersOfCosOfFunctionRewritingFunctionVariables_constants (.complexWithHeads E)

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .sin (.var "v")) (.var "p")))
          (.pow (.app1 .cos (.var "v")) (.var "p")))
      rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.var "u") (.pow (.app1 .sin (.app2 .mul (.int 2) (.var "v")))
          (.var "p")))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "u" = u, env "v" = v at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.fn.sin_two v
  have hs := L.pow.ne_zero _ _ h1
  have hk := L.pow.ne_zero _ _ h2
  have h0 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hs rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hk rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h0 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (v := I.sin (2 * v)) (e := (k : 𝕜))
      (r := 2 ^ k * (I.sin v) ^ k * (I.cos v) ^ k) k
    (by rw [h3]; exact mul_ne_zero (mul_ne_zero h0 hs) hk) rfl (by rw [h3, mul_zpow, mul_zpow])
  rw [p1.2, p2.2, p3.2, p4.2]
  have h5 := zpow_ne_zero k h0
  refine ⟨p4.1, ⟨p3.1, h5⟩, ?_⟩
  field_simp

theorem rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .sin (.var "v")) (.var "p")))
      (.pow (.app1 .cos (.var "v")) (.var "p")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .sin (.app2 .mul (.int 2) (.var "v")))
        (.var "p")))])
    (by decide) (by decide) {} fun E => rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .sin (.var "v")) (.var "p")))
      (.pow (.app1 .cos (.var "v")) (.var "p")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .sin (.app2 .mul (.int 2) (.var "v")))
        (.var "p")))])
    (by decide) (by decide) {} fun E => rubi04_07_09Rule059FunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingFunctionVariables_constants (.complexWithHeads E)

theorem rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_real.off_all_cuts_real)

theorem rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi04_07_09Rule092PowerOfSecOfFunctionTimesPowerOfLinearInTanOfFunctionRewriting_holds_off_all_cuts)

theorem rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_real.off_all_cuts_real)

theorem rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables.heads
    rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi04_07_09Rule093PowerOfCscOfFunctionTimesPowerOfLinearInCotOfFunctionRewriting_holds_off_all_cuts)

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables.heads rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul (.var "u")
      (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.var "v")))
      (.app2 .mul (.var "b") (.app1 .sin (.var "v")))) (.var "n")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app2 .mul (.var "a")
        (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a"))
        (.pow (.var "b") (.int (-1)))) (.var "v")))) (.var "n")))])
    (by decide) (by decide) {} fun E => rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_holds_of_laws (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (.complexWithHeads E) Section04_07_09.isotropic_cos_add_sin_eq_exp_complex

/-- Over ℝ no `a` and `b` meet the conditions. -/
theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables_no_real_instance : rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingFunctionVariables.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads
    rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads
    rubi04_07_09Rule051PowerOfSinOfQuotientOfLinearByLinearUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads
    rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads
    rubi04_07_09Rule052PowerOfCosOfQuotientOfLinearByLinearUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
