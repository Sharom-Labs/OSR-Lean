module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules005To017AndVersion4_16Rules005To016
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated.conditions rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated.body rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated.result rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  exact ⟨H7, H8⟩

theorem rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated_holds_real : rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated.HoldsForAllExponents .real := rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated.conditions rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated.body rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated.result rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨H1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  exact ⟨H8, H9⟩

theorem rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Version4_16Rule005LinearTimesTwoLinearPowersUnevaluated_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting.conditions rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting.body rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting.result rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p,
      env "a" = a, env "b" = b at *
  obtain ⟨-, -, -, -, -, -, -, -, hk0, k, hk⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have p1 := L.shift (e := p + -1 * (k : 𝕜)) 1 (-k) h2 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  rw [hk, p1.2, p2.2]
  refine ⟨⟨⟨hk0, p1.1⟩, ⟨h1, hk0, p2.1⟩, h3⟩, ?_⟩
  have h5 := zpow_ne_zero k h4
  rw [zpow_one, zpow_neg]
  field_simp

theorem rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting.heads rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting.heads], fun E _ => rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting.heads rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting.heads], fun E _ => rubi01_01_01_03Rule017TwoLinearPowersOverLinearRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

theorem rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting.conditions rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting.body rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting.result rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p,
      env "a" = a, env "b" = b at *
  obtain ⟨-, -, -, -, -, -, -, -, hk0, k, hk⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have p1 := L.shift (e := p + -1 * (k : 𝕜)) 1 (-k) h2 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  rw [hk, p1.2, p2.2]
  refine ⟨⟨⟨hk0, p1.1⟩, ⟨h1, hk0, p2.1⟩, h3⟩, ?_⟩
  have h5 := zpow_ne_zero k h4
  rw [zpow_one, zpow_neg]
  field_simp

theorem rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting.heads rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting.heads rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule016TwoLinearPowersOverLinearRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
