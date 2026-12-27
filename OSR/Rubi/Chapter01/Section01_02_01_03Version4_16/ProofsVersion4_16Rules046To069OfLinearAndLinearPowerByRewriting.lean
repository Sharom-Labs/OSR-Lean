module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules046To069
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.conditions rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.body rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c,
      env "p" = p at *
  obtain ⟨-, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H8⟩, hp1.1, H8⟩, H1, ?_⟩
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  field_simp

theorem rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.heads rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.heads], fun E _ => rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.heads rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.heads], fun E _ => rubi01_02_01_03Version4_16Rule046XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting.conditions rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting.body rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting.result rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, -, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  refine ⟨⟨H7, H8⟩, ?_⟩
  ring

theorem rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting.heads rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting.heads], fun E _ => rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting.heads rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting.heads], fun E _ => rubi01_02_01_03Version4_16Rule068LinearPowerTimesLinearOverQuadraticRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting.conditions rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting.body rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting.result rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c at *
  obtain ⟨H1, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  refine ⟨⟨H6, H7⟩, ?_⟩
  ring

theorem rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting.heads rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting.heads], fun E _ => rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting.heads rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting.heads], fun E _ => rubi01_02_01_03Version4_16Rule069LinearPowerTimesLinearOverQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
