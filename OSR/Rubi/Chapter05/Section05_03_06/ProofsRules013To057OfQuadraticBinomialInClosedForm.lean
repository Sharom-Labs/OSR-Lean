module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 5.3.6 #13. -/
theorem rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm_holds_of_laws (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm.conditions rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm.body rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm.result rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "c" = c, env "d" = d at *
  obtain ⟨rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  refine ⟨⟨⟨H5, mul_ne_zero (mul_ne_zero (H2) (H3)) (H1)⟩, fun _ => FunctionHasDerivativeAt.arctan ac H5 rfl⟩, ?_⟩
  have hx1 : 1 + (a * x) ^ 2 ≠ 0 := (ac.ne _ H5)
  generalize I.arctan (a * x) = X1 at *
  generalize I.exp (n * X1) = X2 at *
  generalize eD1 : 1 + (a * x) ^ 2 = D1 at *
  generalize eD2 : c + a ^ 2 * c * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm.heads rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm.heads], fun E _ =>
      (rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)).antiderivative_holds_of_no_integrals⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm.heads rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      (rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)).antiderivative_holds_of_no_integrals

/-- RUBI 5.3.6 #55. -/
theorem rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm_holds_of_laws (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm.conditions rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm.body rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm.result rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "a" = a, env "c" = c, env "d" = d at *
  obtain ⟨rfl, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  refine ⟨⟨⟨⟨H5, H6⟩, mul_ne_zero (mul_ne_zero (H2) (H3)) (H1)⟩, fun _ => FunctionHasDerivativeAt.arctan ac H6 rfl⟩,
      ?_⟩
  have hn1 : x ≠ 0 := fun h => H5 (by linear_combination a * h)
  have hx1 : 1 + (a * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H6)
  generalize I.arctan (a * x)⁻¹ = X1 at *
  generalize I.exp (n * X1) = X2 at *
  generalize eD1 : 1 + (a * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : c + a ^ 2 * c * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm.heads rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm.heads], fun E _ =>
      (rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)).antiderivative_holds_of_no_integrals⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm.heads rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      (rubi05_03_06Rule057ExpOfArccotOverQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)).antiderivative_holds_of_no_integrals

end OSR.Rubi
