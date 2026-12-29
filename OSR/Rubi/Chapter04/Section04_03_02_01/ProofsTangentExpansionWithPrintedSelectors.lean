module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsWithPrincipalValues
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.3.2.1: integrands rewritten by an identity -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The released formula before the added nonzero-root test. -/
def rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionAsPrinted : CalculusRule := { rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion with
  id := "integration.rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionAsPrinted"
  legacyId := none
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.pow (.var "c") (.int 2))
        (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))))) (.int 0)] }

/-- Over the reals a zero coefficient norm forces both coefficients to vanish,
so the source has no value there. -/
theorem rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionAsPrinted_holds_real : rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionAsPrinted.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionAsPrinted, rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion, FieldInterpretation.real, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hF ⊢
  obtain ⟨T0, ⟨-, h2⟩, S0⟩ := hF
  have R0 : Real.sqrt (env "a" ^ 2 + env "b" ^ 2) ≠ 0 := by
    intro h
    have hz := (Real.sqrt_eq_zero').mp h
    have ha : env "a" = 0 := by nlinarith [sq_nonneg (env "a"), sq_nonneg (env "b")]
    have hb : env "b" = 0 := by nlinarith [sq_nonneg (env "a"), sq_nonneg (env "b")]
    exact S0 (by simp [ha, hb])
  have two : (2 : ℝ) * Real.sqrt (env "a" ^ 2 + env "b" ^ 2) ≠ 0 := mul_ne_zero two_ne_zero R0
  have h1 : intValue? (2 : ℝ) = some 2 ∧ 0 ≤ env "a" ^ 2 + env "b" ^ 2 :=
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), by positivity⟩
  exact ⟨⟨⟨⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩, ⟨h1, h1, T0⟩, ⟨T0, h2⟩, S0⟩,
    ⟨⟨h1, two⟩, h1, two⟩, by field_simp; ring⟩

/-- The printed nonzero norm test suffices over ℂ, since the root of a
constant has its principal value, including on the cut. -/
theorem rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionAsPrinted_holds_complex : rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionAsPrinted.HoldsForAllExponents .complex := by
  have h := rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion_holds_complex
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionAsPrinted, rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion] at h ⊢
  intro env hc t hF
  refine h env (fun c hm => ?_) t hF
  obtain rfl := List.mem_singleton.mp hm
  have hz := hc _ (List.mem_cons_self ..)
  simp only [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, true_and,
    FieldInterpretation.complex, PrincipalDomain.complex] at hz ⊢
  refine ⟨?_, ?_⟩
  · norm_num [Expr.variesWith, Expr.varList, intValue?_eq_some_iff,
      show ∃ n : ℤ, (2 : ℂ) = n ∧ (n < 0 → env "a" ≠ 0) from ⟨2, by norm_num, by omega⟩,
      show ∃ n : ℤ, (2 : ℂ) = n ∧ (n < 0 → env "b" ≠ 0) from ⟨2, by norm_num, by omega⟩]
  · intro h0
    simp only [ComplexFunctions.sqrt, Int.cast_zero] at h0
    exact hz.2 (by simpa only [Int.cast_zero] using ((Complex.cpow_eq_zero_iff _ _).1 h0).1)

/-- Split the numerator linearly instead of dividing by the coefficient norm. -/
def rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator : CalculusRule := { rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion with
  id := "integration.rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator"
  legacyId := none
  conditions := []
  result := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))
  integrals := [("I1", (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))), ("I2", .app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))] }

theorem rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator.conditions rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator.body rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator.result rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator, rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hF ⊢
  obtain ⟨T0, ⟨-, h2⟩, S0⟩ := hF
  exact ⟨⟨⟨⟨T0, h2⟩, S0⟩, T0, ⟨T0, h2⟩, S0⟩, by ring⟩

theorem rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator_holds_real : rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator.HoldsForAllExponents .real := rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator_holds_of_laws InterpretationLaws.real

theorem rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator_holds_complex : rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi04_03_02_01Rule017LinearInTanOverSqrtOfLinearInTanExpansionByNumerator_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
