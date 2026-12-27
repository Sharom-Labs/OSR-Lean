module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting.conditions rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting.body rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting.result rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hn1 : P.pow x r * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x r) (e := (k1 : 𝕜)) (r := (P.pow x r
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, ])
  simp only [hp1.2]
  refine ⟨⟨⟨H13, H14⟩, H10, H11, hp1.1⟩, ?_⟩
  ring

theorem rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting.heads], fun E _ => rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting.heads], fun E _ => rubi03_01_04Rule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.conditions rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.body rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.result rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, ⟨H14, H15⟩, H16⟩ := hF
  have hn1 : P.pow x r * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x r) (e := (k1 : 𝕜)) (r := (P.pow x r
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show d + e * P.pow x r = (P.pow x r * e + d) by ring, ])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H14, H15⟩, H16⟩, H11, H12, hp1.1⟩, ?_⟩
  ring

theorem rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads], fun E _ => rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.heads], fun E _ => rubi03_01_04Rule029XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
