module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules045To046
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.conditions rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.body rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.result rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "r" = r, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  exact ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩

theorem rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule045XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.conditions rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.body rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.result rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "r" = r, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c,
      env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩

theorem rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.heads rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi01_02_02_07Rule046XPowerTimesPolynomialTimesTwoPolynomialPowersUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
