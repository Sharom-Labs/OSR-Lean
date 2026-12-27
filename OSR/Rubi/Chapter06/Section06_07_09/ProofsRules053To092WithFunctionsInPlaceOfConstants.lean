module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules003To091ByReduction
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules092To096ByExpansion
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules053To092WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.ArbitraryFunctions
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RewrittenFunctions
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 6.7.9: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .sinh (.var "v")) (.var "p")))
          (.pow (.app1 .sinh (.var "v")) (.var "q")))
      rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.var "u") (.pow (.app1 .sinh (.var "v"))
          (.app2 .add (.var "p") (.var "q"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v at *
  obtain ⟨⟨hw, h1⟩, -, h2⟩ := hF
  have p := L.pow_eq_of_two_exponent_integer_shift (v := I.fn .sinh v) (e := p + q)
      (r := P.pow (I.fn .sinh v) p * P.pow (I.fn .sinh v) q)
    1 1 0 (And.intro h1 h2).1 (And.intro h1 h2).2 rfl (by push_cast; ring)
        (by simp only [zpow_one, zpow_zero, mul_one])
  rw [p.2]
  exact ⟨⟨hw, p.1⟩, by ring⟩

theorem rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .sinh (.var "v")) (.var "p")))
      (.pow (.app1 .sinh (.var "v")) (.var "q")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .sinh (.var "v"))
        (.app2 .add (.var "p") (.var "q"))))])
    (by decide) (by decide) {} fun E => rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .sinh (.var "v")) (.var "p")))
      (.pow (.app1 .sinh (.var "v")) (.var "q")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .sinh (.var "v"))
        (.app2 .add (.var "p") (.var "q"))))])
    (by decide) (by decide) {} fun E => rubi06_07_09Rule055FunctionTimesTwoPowersOfSinhOfFunctionRewritingFunctionVariables_constants (.complexWithHeads E)

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .cosh (.var "v")) (.var "p")))
          (.pow (.app1 .cosh (.var "v")) (.var "q")))
      rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.var "u") (.pow (.app1 .cosh (.var "v"))
          (.app2 .add (.var "p") (.var "q"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q, env "u" = u, env "v" = v at *
  obtain ⟨⟨hw, h1⟩, -, h2⟩ := hF
  have p := L.pow_eq_of_two_exponent_integer_shift (v := I.fn .cosh v) (e := p + q)
      (r := P.pow (I.fn .cosh v) p * P.pow (I.fn .cosh v) q)
    1 1 0 (And.intro h1 h2).1 (And.intro h1 h2).2 rfl (by push_cast; ring)
        (by simp only [zpow_one, zpow_zero, mul_one])
  rw [p.2]
  exact ⟨⟨hw, p.1⟩, by ring⟩

theorem rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .cosh (.var "v")) (.var "p")))
      (.pow (.app1 .cosh (.var "v")) (.var "q")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .cosh (.var "v"))
        (.app2 .add (.var "p") (.var "q"))))])
    (by decide) (by decide) {} fun E => rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .cosh (.var "v")) (.var "p")))
      (.pow (.app1 .cosh (.var "v")) (.var "q")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .cosh (.var "v"))
        (.app2 .add (.var "p") (.var "q"))))])
    (by decide) (by decide) {} fun E => rubi06_07_09Rule056FunctionTimesTwoPowersOfCoshOfFunctionRewritingFunctionVariables_constants (.complexWithHeads E)

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .sinh (.var "v")) (.var "p")))
          (.pow (.app1 .cosh (.var "v")) (.var "p")))
      rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.var "u") (.pow (.app1 .sinh (.app2 .mul (.int 2) (.var "v")))
          (.var "p")))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "u" = u, env "v" = v at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have h3 : I.fn .sinh (2 * v) = 2 * I.fn .sinh v * I.fn .cosh v := by
    rw [L.fn.sinh_exp (2 * v), L.fn.sinh_exp v, L.fn.cosh_exp v,
      show 2 * v = v + v by ring, L.fn.exp_add]
    have h := L.fn.exp_ne v
    field_simp
    ring
  have hs := L.pow.ne_zero _ _ h1
  have hk := L.pow.ne_zero _ _ h2
  have h0 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hs rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hk rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h0 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (v := I.fn .sinh (2 * v)) (e := (k : 𝕜))
      (r := 2 ^ k * (I.fn .sinh v) ^ k * (I.fn .cosh v) ^ k) k
    (by rw [h3]; exact mul_ne_zero (mul_ne_zero h0 hs) hk) rfl (by rw [h3, mul_zpow, mul_zpow])
  rw [p1.2, p2.2, p3.2, p4.2]
  have h5 := zpow_ne_zero k h0
  refine ⟨⟨L.sinh_defined _, p4.1⟩, ⟨p3.1, h5⟩, ?_⟩
  field_simp

theorem rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .sinh (.var "v")) (.var "p")))
      (.pow (.app1 .cosh (.var "v")) (.var "p")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .sinh (.app2 .mul (.int 2) (.var "v")))
        (.var "p")))])
    (by decide) (by decide) {} fun E => rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app1 .sinh (.var "v")) (.var "p")))
      (.pow (.app1 .cosh (.var "v")) (.var "p")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app1 .sinh (.app2 .mul (.int 2) (.var "v")))
        (.var "p")))])
    (by decide) (by decide) {} fun E => rubi06_07_09Rule061FunctionTimesPowerOfSinhOfFunctionTimesPowerOfCoshOfFunctionRewritingFunctionVariables_constants (.complexWithHeads E)

theorem rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting_holds_real.off_all_cuts_real)

theorem rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting_holds_off_all_cuts)

theorem rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting_holds_real.off_all_cuts_real)

theorem rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["v"]) (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting_holds_off_all_cuts)

theorem rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul (.var "u")
      (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cosh (.var "v")))
      (.app2 .mul (.var "b") (.app1 .sinh (.var "v")))) (.var "n")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app2 .mul (.var "a")
        (.app1 .exp (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.var "v"))))
        (.var "n")))])
    (by decide) (by decide) {} fun E => rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_of_laws (.realWithHeads E)

theorem rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables.heads
    rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul (.var "u")
      (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cosh (.var "v")))
      (.app2 .mul (.var "b") (.app1 .sinh (.var "v")))) (.var "n")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app2 .mul (.var "a")
        (.app1 .exp (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.var "v"))))
        (.var "n")))])
    (by decide) (by decide) {} fun E => rubi06_07_09Rule092FunctionTimesPowerOfLinearInCoshOfFunctionAndSinhOfFunctionRewritingNondegenerate_holds_of_laws (.complexWithHeads E)

theorem rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads
    rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads
    rubi06_07_09Rule053PowerOfSinhOfQuotientOfLinearByLinearUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads
    rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables.heads
    rubi06_07_09Rule054PowerOfCoshOfQuotientOfLinearByLinearUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
