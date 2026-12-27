module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.LogarithmDerivatives
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.1.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_01_01Rule015OneOverXClosedForm` with a change: ln(x) becomes ln|x|. Without it: the printed result contains ln(x),
which has no value over ℝ where x is negative, although the integrand has one. -/
def rubi01_01_01_01Rule015OneOverXClosedFormCorrected : CalculusRule := {rubi01_01_01_01Rule015OneOverXClosedForm with
  id := rubi01_01_01_01Rule015OneOverXClosedForm.id ++ "Corrected"
  result := (.app2 .mul (.var "a") (.app1 .ln (.app1 .abs (.var "x"))))}

theorem rubi01_01_01_01Rule015OneOverXClosedFormCorrected_holds_real : rubi01_01_01_01Rule015OneOverXClosedFormCorrected.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_01_01_01Rule015OneOverXClosedFormCorrected.conditions rubi01_01_01_01Rule015OneOverXClosedFormCorrected.body rubi01_01_01_01Rule015OneOverXClosedFormCorrected.result
  intro env hcs t hF
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by simpa [rubi01_01_01_01Rule015OneOverXClosedFormCorrected, rubi01_01_01_01Rule015OneOverXClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using hv
  refine ⟨hx.mono fun v hv => by simpa [rubi01_01_01_01Rule015OneOverXClosedFormCorrected, rubi01_01_01_01Rule015OneOverXClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using hv, ?_⟩
  have d := (Real.hasDerivAt_log hx.self_of_nhds).const_mul (env "a")
  simpa [rubi01_01_01_01Rule015OneOverXClosedFormCorrected, rubi01_01_01_01Rule015OneOverXClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using d

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_01_01Version4_16Rule001OneOverXClosedForm` with a change: ln(x) becomes ln|x|. Without it: the printed result contains ln(x),
which has no value over ℝ where x is negative, although the integrand has one. -/
def rubi01_01_01_01Version4_16Rule001OneOverXClosedFormCorrected : CalculusRule := {rubi01_01_01_01Version4_16Rule001OneOverXClosedForm with
  id := rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.id ++ "Corrected"
  result := (.app1 .ln (.app1 .abs (.var "x")))}

theorem rubi01_01_01_01Version4_16Rule001OneOverXClosedFormCorrected_holds_real : rubi01_01_01_01Version4_16Rule001OneOverXClosedFormCorrected.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_01_01_01Version4_16Rule001OneOverXClosedFormCorrected.conditions rubi01_01_01_01Version4_16Rule001OneOverXClosedFormCorrected.body rubi01_01_01_01Version4_16Rule001OneOverXClosedFormCorrected.result
  intro env hcs t hF
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by simpa [rubi01_01_01_01Version4_16Rule001OneOverXClosedFormCorrected, rubi01_01_01_01Version4_16Rule001OneOverXClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using hv
  refine ⟨hx.mono fun v hv => by simpa [rubi01_01_01_01Version4_16Rule001OneOverXClosedFormCorrected, rubi01_01_01_01Version4_16Rule001OneOverXClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using hv, ?_⟩
  have d := Real.hasDerivAt_log hx.self_of_nhds
  simpa [rubi01_01_01_01Version4_16Rule001OneOverXClosedFormCorrected, rubi01_01_01_01Version4_16Rule001OneOverXClosedForm, assignmentWithIntegralValues, RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, definedWithPowers_ln_iff_real, definedWithPowers_abs_iff_real, evalWithPowers,
      RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, eval_ln_abs] using d

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_01_01Rule026XPowerRewriting` with a change: x^(n p) becomes |x|^(n p), in the coefficient and in the integral that
remains. The condition is that p is not an integer; the other tests are not needed. Without it: for
x < 0 and an even n the integrand has a value, but x^(n p) has none over ℝ if n p is not an integer,
and otherwise the quotient (a xⁿ)^p/x^(n p) can change its sign at 0. -/
def rubi01_01_01_01Rule026XPowerRewritingCorrected : CalculusRule := {rubi01_01_01_01Rule026XPowerRewriting with
  id := rubi01_01_01_01Rule026XPowerRewriting.id ++ "Corrected"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))))]
  conditions := [.nint (.var "p")]}

theorem rubi01_01_01_01Rule026XPowerRewritingCorrected_holds_real : rubi01_01_01_01Rule026XPowerRewritingCorrected.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rubi01_01_01_01Rule026XPowerRewritingCorrected, rubi01_01_01_01Rule026XPowerRewriting,
      List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
    have hp : ¬ ∃ k : ℤ, env "p" = k := by
      rintro ⟨k, hk⟩
      exact hc ⟨k, hk⟩
    generalize env "a" = a, env "n" = n, env "p" = p at *
    simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined,
      true_and, and_true] at hF ⊢
    obtain ⟨ha, hx, e⟩ := rpow_monomial hp hF.1 hF.2
    have h1 := Real.rpow_pos_of_pos hx (n * p)
    refine ⟨.inl hx, ⟨hF, .inl hx, h1.ne'⟩, ?_⟩
    rw [inv_mul_cancel_right₀ h1.ne']
  · simp only [rubi01_01_01_01Rule026XPowerRewritingCorrected, rubi01_01_01_01Rule026XPowerRewriting,
      List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF hG ⊢
    have hp : ¬ ∃ k : ℤ, env "p" = k := by
      rintro ⟨k, hk⟩
      exact hc ⟨k, hk⟩
    generalize env "a" = a, env "n" = n, env "p" = p at *
    simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined,
      true_and, and_true] at hF hG ⊢
    obtain ⟨-, hx, e⟩ := rpow_monomial hp hF.1 hF.2
    obtain ⟨-, hy, l⟩ := rpow_monomial hp hG.1 hG.2
    rw [e, l, mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hx _).ne',
      mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hy _).ne']

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting` with a change: the factor (a x)^(i p) becomes |a x|^(i p), in the coefficient and in
the integral that remains, which is now that of u (a x)^m |a x|^(i p). The conditions are that p is
not an integer, and a ≠ 0; the other tests are not needed. Without it: for x < 0 and an even i the
integrand has a value, but (a x)^(i p) has none over ℝ if i p is not an integer. -/
def rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrected : CalculusRule := {rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting with
  id := rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting.id ++ "Corrected"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "i") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.app2 .mul (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m")) (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "i") (.var "p"))))))]
  conditions := [.nint (.var "p"), .ne (.var "a") (.int 0)]}

theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrected_holds_real : rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrected.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrected, rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting,
      List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
    have hp : ¬ ∃ k : ℤ, env "p" = k := by
      rintro ⟨k, hk⟩
      exact hc.1 ⟨k, hk⟩
    generalize env "a" = a, env "b" = b, env "i" = i, env "m" = m, env "p" = p, env "u" = u at *
    simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined,
      true_and, and_true] at hF ⊢
    obtain ⟨hb, hx, e⟩ := rpow_monomial hp hF.2.1 hF.2.2
    have hax : 0 < |a * x| := by rw [abs_mul]; exact mul_pos (abs_pos.2 hc.2) hx
    have h1 := Real.rpow_pos_of_pos hax (i * p)
    refine ⟨⟨hF.1, .inl hax⟩, ⟨hF.2, .inl hax, h1.ne'⟩, ?_⟩
    generalize |a * x| ^ (i * p) = X at *
    field_simp
  · simp only [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingCorrected, rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting,
      List.cons_append, List.nil_append,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF hG ⊢
    have hp : ¬ ∃ k : ℤ, env "p" = k := by
      rintro ⟨k, hk⟩
      exact hc.1 ⟨k, hk⟩
    generalize env "a" = a, env "b" = b, env "i" = i, env "m" = m, env "p" = p, env "u" = u at *
    simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined,
      true_and, and_true] at hF hG ⊢
    obtain ⟨-, hx, e⟩ := rpow_monomial hp hF.2.1 hF.2.2
    obtain ⟨-, hy, l⟩ := rpow_monomial hp hG.2.1 hG.2.2
    have h1 := Real.rpow_pos_of_pos hx (i * p)
    have h2 := Real.rpow_pos_of_pos hy (i * p)
    have h3 := Real.rpow_pos_of_pos (abs_pos.2 hc.2) (i * p)
    rw [e, l, abs_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    field_simp

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_01_01Rule026XPowerRewriting` with a change: only points x are taken where x is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of the
power x^(n p), although the integrand is differentiable there. -/
def rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts : CalculusRule := {rubi01_01_01_01Rule026XPowerRewriting with
  id := rubi01_01_01_01Rule026XPowerRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [(.var "x")]}

/-- The heads `rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.var "x") (.app2 .mul (.var "n") (.var "p")))) rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts.body)
      rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts.result rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts, rubi01_01_01_01Rule026XPowerRewriting, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "p" = p, env "a" = a at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := n * p + -1) (r := P.pow x (n * p) * x⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hp3 := L.shift (v := a * P.pow x n) (e := p + -1) (r := P.pow (a * P.pow x n) p * (a * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp3.2, and_true]
  refine ⟨H3, ⟨⟨H4, H5⟩, H3, (L.pow_ne H3)⟩, fun ψ => ?_⟩
  have hx1 : P.pow x (n * p) ≠ 0 := (L.pow_ne H3)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow x (n * p) = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X2) p = X3 at *
  field_simp
  ring

theorem rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts.heads rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ env hc t hF he => by
      have h1 := ReductionHoldsForAllExponents.hasDerivAt_of_added_zero_term (rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts_holds_of_laws (.complex_away_from_log_cut E)) hc hF (he.mono fun v hv => by
        exact ⟨by simp [DefinedWithPowers], by simp [DefinedWithPowers], .inr (.inl (hv _ (by simp [rubi01_01_01_01Rule026XPowerRewritingAwayFromBranchCuts])))⟩)
      exact h1

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting` with a change: only points x are taken where a x is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of the
power (a x)^(i p), although the integrand is differentiable there. -/
def rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts : CalculusRule := {rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting with
  id := rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "u") (.int 0), .ne (.var "a") (.int 0), .ne (.var "m") (.int 0), .ne (.var "b") (.int 0), .ne (.var "i") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.var "x"))]}

/-- The heads `rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "i") (.var "p")))) rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts.body)
      rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts.result rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts, rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "i" = i, env "p" = p, env "u" = u, env "m" = m, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := i + -1) (r := P.pow x i * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a * x) (e := i * p + -1) (r := P.pow (a * x) (i * p) * (a * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := a * x) (e := m + i * p) (r := P.pow (a * x) (i * p) * P.pow (a * x) m) 1 1 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hp4 := L.shift (v := b * P.pow x i) (e := p + -1) (r := P.pow (b * P.pow x i) p * (b * P.pow x i)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp4.2, and_true]
  refine ⟨hp3.1, ⟨⟨H8, H9⟩, H6, (L.pow_ne H6)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (a * x) (i * p) ≠ 0 := (L.pow_ne H6)
  have hx2 : P.pow x i ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a * x) (i * p) = X1 at *
  generalize P.pow (a * x) m = X2 at *
  generalize P.pow x i = X3 at *
  generalize P.pow (b * X3) p = X4 at *
  field_simp
  ring

theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts.heads rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ env hc t hF he => by
      have h1 := ReductionHoldsForAllExponents.hasDerivAt_of_added_zero_term (rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts_holds_of_laws (.complex_away_from_log_cut E)) hc hF (he.mono fun v hv => by
        exact ⟨by simp [DefinedWithPowers], by simp [DefinedWithPowers], .inr (.inl (hv _ (by simp [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts])))⟩)
      exact h1

theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts.heads rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewritingAwayFromBranchCuts_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_01_01Rule015OneOverXClosedForm` with a change: only points x are taken where x is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of ln(x),
although the integrand is differentiable there. -/
def rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts : CalculusRule := {rubi01_01_01_01Rule015OneOverXClosedForm with
  id := rubi01_01_01_01Rule015OneOverXClosedForm.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "a") (.int 0)]
  offCutComplex := [(.var "x")]}

/-- The heads `rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app1 .ln (.var "x"))) rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts.body)
      rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts.result rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts, rubi01_01_01_01Rule015OneOverXClosedForm, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  refine ⟨⟨H2, fun _ => FunctionHasDerivativeAt.ln lc H2 rfl⟩, ?_⟩
  ring

theorem rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts.heads rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ env hc t hF he => by
      have h1 := ReductionHoldsForAllExponents.hasDerivAt_of_added_zero_term (rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) hc hF (he.mono fun v hv => by
        exact ⟨by simp [DefinedWithPowers], hv _ (by simp [rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts])⟩)
      exact by
        have h2 := h1.2 (fun _ _ => 0) (by simp [rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts, rubi01_01_01_01Rule015OneOverXClosedForm])
        simpa [assignmentWithIntegralValues, rubi01_01_01_01Rule015OneOverXClosedFormAwayFromBranchCuts, rubi01_01_01_01Rule015OneOverXClosedForm] using h2

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_01_01_01Version4_16Rule001OneOverXClosedForm` with a change: only points x are taken where x is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of ln(x),
although the integrand is differentiable there. -/
def rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts : CalculusRule := {rubi01_01_01_01Version4_16Rule001OneOverXClosedForm with
  id := rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.id ++ "AwayFromBranchCuts"
  offCutComplex := [.var "x"]}

/-- The heads `rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts.heads rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hc t hF he => by
      have h1 : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := he.mono fun v hv => by
        simpa [evalWithPowers, rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts, rubi01_01_01_01Version4_16Rule001OneOverXClosedForm] using hv (.var "x") (by simp [rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts])
      refine ⟨h1.mono fun v hv => ⟨trivial, by
        change Function.update env rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts.x v "x" ∈ Complex.slitPlane
        simpa [rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts, rubi01_01_01_01Version4_16Rule001OneOverXClosedForm] using hv⟩, ?_⟩
      have h2 := (LogDerivativeLaws.complex_away_from_log_cut E).ln t h1.self_of_nhds
      have h3 : evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" t) rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.body =
          t⁻¹ := by
        have K := (InterpretationLaws.complex_away_from_log_cut E).pow
        simp [rubi01_01_01_01Version4_16Rule001OneOverXClosedForm, evalWithPowers, K.pow_neg_one]
      change HasDerivAt _ (evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env "x" t) rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.body) t
      rw [h3]
      simpa [rubi01_01_01_01Version4_16Rule001OneOverXClosedFormAwayFromBranchCuts, rubi01_01_01_01Version4_16Rule001OneOverXClosedForm, evalWithPowers] using h2

end OSR.Rubi
