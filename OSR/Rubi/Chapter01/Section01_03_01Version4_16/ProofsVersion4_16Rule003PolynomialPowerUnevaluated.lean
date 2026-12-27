module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01Version4_16.StatedVersion4_16Rule003
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated.conditions rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated.body rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated.result rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, H1⟩ := hc
  obtain ⟨H2, H3⟩ := hF
  exact ⟨H2, H3⟩

theorem rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated.heads rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated.heads rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated.heads, Heads.isPolynomial],
      fun E _ => rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
