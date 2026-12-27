module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.3 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm` with a change: the conditions a ≠ 0 and c ≠ 0; the test b c ≠ a d is not needed.
Without it: the result divides by a c, so it has no value where that is 0, although the integrand
has one. -/
def rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate : CalculusRule := {rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm with
  id := rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm.id ++ "Nondegenerate"
  conditions := [
    .eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))
      (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1)))
      (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0),
    .ne (.var "a") (.int 0), .ne (.var "c") (.int 0)]}

theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate.conditions rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate.body rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate.result rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate, rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨hq1, hq2, H2, H3⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d * x ^ 2) q) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero H2 H3⟩, ?_⟩
  generalize P.pow (c + d * x ^ 2) q = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  field_simp
  linear_combination (X1 * X2 * (b * d * x ^ 4 + x ^ 2 * (a * d + b * c))) * hq1 +
    (-2 * X1 * X2 * x ^ 2) * hq2

theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_real : rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .real := (rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_complex : rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormNondegenerate_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting` with a change: the absolute value |1 + d x²/c| under the root, in the coefficient and
in the integral that remains. The variant holds for every c ≠ 0. Without it: over ℝ the printed
result contains √(1 + d x²/c), which has no value for c < 0 where the integrand has one. The printed
form is right over ℝ exactly for c > 0, and RUBI uses the rule when c is not known to be positive.
-/
def rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCorrected : CalculusRule := {rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting with
  id := rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.id ++ "Corrected"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.int 2))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.int 2))))) (.int 2)) (.int (-1)))))]
  conditions := [.ne (.var "c") (.int 0)]}

theorem rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCorrected_holds_real : rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCorrected.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF ⊢
    have hv : 0 < c + d * x ^ 2 := pos_of_real_sqrt_ne_zero (by exact hF.2.2)
    have hr := sqrt_abs_ratio (a := c) (r := 1 + d * c⁻¹ * x ^ 2) hv (by field_simp)
    have h4 := hr.2
    have h5 := (Real.sqrt_pos.2 hv).ne'
    have h6 := abs_nonneg (1 + d * c⁻¹ * x ^ 2)
    refine ⟨by (try simp only [ne_eq, mul_eq_zero, not_or] at hF ⊢); tauto, by tauto, ?_⟩
    field_simp

  · simp only [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCorrected, rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,
      AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
      zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
      List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    simp only [real_root_two, real_root_defined_two, real_interpretation_abs_eq, real_abs_defined, real_lt,
      true_and, and_true] at hc hF hG ⊢
    have hx : 0 < c + d * x ^ 2 := pos_of_real_sqrt_ne_zero (by exact hF.2.2)
    have hy : 0 < c + d * y ^ 2 := pos_of_real_sqrt_ne_zero (by exact hG.2.2)
    rw [(sqrt_abs_ratio (a := c) (r := 1 + d * c⁻¹ * x ^ 2) hx (by field_simp)).1,
      (sqrt_abs_ratio (a := c) (r := 1 + d * c⁻¹ * y ^ 2) hy (by field_simp)).1]

end OSR.Rubi
