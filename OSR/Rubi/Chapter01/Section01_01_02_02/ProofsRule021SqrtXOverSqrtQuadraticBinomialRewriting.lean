module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.2 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting` with a change: the absolute value |1 + b x²/a| under the root, in the coefficient and
in the integral that remains. The variant holds for every a ≠ 0. Without it: over ℝ the printed
result contains √(1 + b x²/a), which has no value for a < 0 where the integrand has one. The printed
form is right over ℝ exactly for a > 0, and RUBI uses the rule when a is not known to be positive.
-/
def rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingCorrected : CalculusRule := {rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting with
  id := rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.id ++ "Corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.pow (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))) (.int 2)) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0)]}

theorem rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingCorrected_holds_real : rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingCorrected.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hv : 0 < a + b * x ^ 2 := pos_of_real_sqrt_ne_zero (by exact hF.2.2)
    have hr := sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hv (by field_simp)
    have h4 := hr.2
    have h5 := (Real.sqrt_pos.2 hv).ne'
    have h6 := abs_nonneg (1 + b * x ^ 2 * a⁻¹)
    refine ⟨by (try simp only [ne_eq, mul_eq_zero, not_or] at hF ⊢); tauto, by tauto, ?_⟩
    field_simp

  · simp only [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have hx : 0 < a + b * x ^ 2 := pos_of_real_sqrt_ne_zero (by exact hF.2.2)
    have hy : 0 < a + b * y ^ 2 := pos_of_real_sqrt_ne_zero (by exact hG.2.2)
    rw [(sqrt_abs_ratio (a := a) (r := 1 + b * x ^ 2 * a⁻¹) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := a) (r := 1 + b * y ^ 2 * a⁻¹) hy (by field_simp)).1]

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of √(1 + b
x²/a), although the integrand is differentiable there. -/
def rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := {rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting with
  id := rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]}

/-- The heads `rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2))) rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.body)
      rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.result rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewriting, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "a" = a at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H3, H4⟩, H5, H6, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hn2 : 1 + b * x ^ 2 * a⁻¹ ≠ 0 := by
    rw [show 1 + b * x ^ 2 * a⁻¹ = ((a + b * x ^ 2)) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (hn1) (H1)
  refine ⟨⟨H5, ⟨H1, H4⟩, (L.root_ne_zero H4 hn2)⟩, ⟨⟨⟨H1, H4⟩, H6, H7⟩, fun _ => hn2, fun _ => hn1⟩, fun ψ => ?_⟩
  have hx1 : I.root (1 + b * x ^ 2 * a⁻¹) 2 ≠ 0 := (L.root_ne_zero H4 hn2)
  generalize I.root (1 + b * x ^ 2 * a⁻¹) 2 = X1 at *
  generalize I.root x 2 = X2 at *
  generalize I.root (a + b * x ^ 2) 2 = X3 at *
  generalize eD1 : 1 + b * x ^ 2 * a⁻¹ = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads])
    (fun E _ => by
      change BranchCutsAreThin _ _ "x" rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.conditions rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.body _
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t _ e he => ?_
      have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
      have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
      obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun v => ⟨trivial, ⟨trivial, definedWithPowers_sq _ trivial⟩, definedWithPowers_inv _ trivial ha⟩,
        (hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv ha hb).congr fun v => by
          simp [evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one]⟩)
    fun E _ env hc t hF he => by
      have h1 := ReductionHoldsForAllExponents.hasDerivAt_of_added_zero_term (rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_of_laws (.complex_away_from_log_cut E)) hc hF (he.mono fun v hv => by
        exact ⟨⟨trivial, ⟨trivial, definedWithPowers_sq _ trivial⟩,
          definedWithPowers_inv _ trivial (ne_zero_of_conditionHoldsWithPowers hc "a" (by simp [rubi01_01_02_02Rule021SqrtXOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts]))⟩, trivial,
          (FieldInterpretation.complex.toInt?_eq _ 2).2 rfl, .inl (hv _ (List.mem_singleton.2 rfl))⟩)
      exact h1

end

end OSR.Rubi
