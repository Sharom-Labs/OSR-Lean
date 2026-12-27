module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules029To060AndUnreleasedRules058To059
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting.conditions rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting.body rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting.result rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H7, H8⟩, hp1.1⟩, H4, H5, H6⟩, ?_⟩
  ring

theorem rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting.heads rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting.heads rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi03_01_05Rule029PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated.conditions rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated.body rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated.result rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, ⟨H7, H8⟩, H9⟩

theorem rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated.heads rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated.heads rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi03_01_05Rule030PolynomialTimesPowerOfLinearInLogOfXPowerOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
