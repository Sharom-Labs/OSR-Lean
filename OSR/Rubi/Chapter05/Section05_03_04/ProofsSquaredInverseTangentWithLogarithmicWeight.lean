module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.CutThinQuadratic
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Squared inverse tangent with a logarithmic weight
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy with
  id := "integration.rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:144"
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  conditions := [.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")),
    .ne (.var "g") (.int 0)] }

noncomputable def rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy.heads

theorem rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions.conditions rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions.body
        rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions.result rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨rfl, H3⟩ := hc
  have H5 : c ≠ 0 := fun h => H3 (by simp [h])
  have hf : f ≠ 0 := right_ne_zero_of_mul H3
  obtain ⟨H6, H7⟩ := hF
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H7) (by linear_combination h)
  have hn2 : 1 + c ^ 2 * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨H6, H7⟩, H7, hn2⟩, ⟨⟨⟨⟨⟨H6, H7⟩, mul_ne_zero (by norm_num) (H3)⟩, H7⟩, H5⟩,
      ⟨fun _ => FunctionHasDerivativeAt.ln lc H6 rfl, fun _ => FunctionHasDerivativeAt.arctan ac H7 rfl⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H7 rfl⟩, ?_⟩
  have hx1 : f + c ^ 2 * f * x ^ 2 ≠ 0 := (lc.ln_ne _ H6)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H7)
  rw [show 1 + c ^ 2 * x ^ 2 = 1 + (c * x) ^ 2 by ring]
  generalize I.ln (f + c ^ 2 * f * x ^ 2) = X1 at *
  generalize I.arctan (c * x) = X2 at *
  generalize eD1 : f + c ^ 2 * f * x ^ 2 = D1 at *
  generalize eD2 : 1 + (c * x) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions.heads, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy.heads], fun E _ => rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws
      (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions.heads, rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopy.heads])
    (fun _ _ env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide)
        (Or.inl (ne_zero_of_conditionHoldsWithPowers hc "g" (by simp [rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions]))) hF)
    fun E _ => rubi05_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
