module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 6.7.8 #47. -/
theorem rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction.conditions rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction.body rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction.result rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  refine ⟨⟨H5, L.sinh_defined _⟩, ⟨⟨⟨H5, L.cosh_defined _⟩, H1⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination b * h)
  generalize I.ln (b * x) = X1 at *
  generalize I.fn .sinh (a * x * X1) = X2 at *
  field_simp
  ring

theorem rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction.heads rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction.heads], fun E _ => rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction.heads rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- RUBI 6.7.8 #48. -/
theorem rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction.conditions rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction.body rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction.result rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  refine ⟨⟨H5, L.cosh_defined _⟩, ⟨⟨⟨H5, L.sinh_defined _⟩, H1⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination b * h)
  generalize I.ln (b * x) = X1 at *
  generalize I.fn .cosh (a * x * X1) = X2 at *
  field_simp
  ring

theorem rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction.heads rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction.heads], fun E _ => rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction.heads rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule052CoshOfProductOfXAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
