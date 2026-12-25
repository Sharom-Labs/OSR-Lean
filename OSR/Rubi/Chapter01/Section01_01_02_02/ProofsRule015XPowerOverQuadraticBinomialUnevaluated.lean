module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules001To033
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.conditions rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.body rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.result rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  exact ⟨H3, H4⟩

theorem rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.heads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.heads], fun E _ => rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.heads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.heads], fun E _ => rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
