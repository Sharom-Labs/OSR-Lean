module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules030To059AndUnreleasedRule061
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting.conditions rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting.body rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting.result rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x) n)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H10, H11⟩, hp1.1⟩, H7, H8, H9⟩, ?_⟩
  ring

theorem rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting.heads rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting.heads rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi03_03Rule030PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated.conditions rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated.body rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated.result rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  exact ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩

theorem rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated.heads rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated.heads rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi03_03Rule031PolynomialTimesPowerOfLinearInLogOfLinearPowerOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
