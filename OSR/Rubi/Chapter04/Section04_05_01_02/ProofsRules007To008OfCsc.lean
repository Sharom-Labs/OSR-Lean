module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules017To030WithPowersOfLinearInCscAndCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Secant
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 13758
  description := "RUBI 4.5.1.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:7" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#7"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "m") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9
  have guard0 := hcs (rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.conditions[0]!) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard0
  have guard1 := hcs (rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard1
  have guard3 := hcs (rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.conditions[3]!) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at guard3
  have positive1 : 0 < m := by
    exact_mod_cast (show 0 < (m:ℝ) by linarith)
  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9]
  all_goals try solve | grind -ring (splits := 5)
  by_cases boundaryCase : m = 1
  · norm_num [boundaryCase]
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner
  ·
    have dom0 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
    have power0_1 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^1 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
        (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-2)) 1 dom0)
    have power0_2 : (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^2 := by
      exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^exponent)
        (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t))))) (m + (-2)) 2 dom0)
    try simp only [power0_1, power0_2]
    generalize (env "a" + (env "b" * (RealFunctions.csc (env "e" + (env "f" * t)))))^(m + (-2)) = W0
    nextTrig at *
    have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
    generalize Real.sin (env "e" + (env "f" * t)) = S at *
    generalize Real.cos (env "e" + (env "f" * t)) = C at *
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_02Rule050CscSquaredTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule002SquareOfLinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule023PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule051CscSquaredTimesPowerOfLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_02Rule054CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule001LinearInCscTimesCscPowerExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule053CscSquaredTimesPowerOfLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule026PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule055CscCubedTimesPowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule056PowerOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule036CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule037CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule075CscPowerOverSqrtOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_02Rule078CscPowerOverSqrtOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #7: lowering `m` by 1. -/
theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, -, -, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2m.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz2
    clear hn1 hn2 hb20
    grind
  · field_simp
    subst hz2
    clear hn1 hn2 hb20
    grind

theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.conditions rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.body rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.result
        rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule008CscOverLinearInCscClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule008CscOverLinearInCscClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hn1 : f * (b + a * I.fn .csc (e + f * x)) ≠ 0 := by
    rw [show f * (b + a * I.fn .csc (e + f * x)) = f * (a * I.fn .csc (e + f * x) + b) by ring]
    exact mul_ne_zero (H1) ((fun h => mul_ne_zero H2 H6 (by
        linear_combination (1) * b * h + 1 * hq1)))
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H4)), H5, hn1⟩, fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H4)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b) / (a * I.fn .csc (e + f * x) + b) ^ 2) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H4)) ?_
  refine eq_of_eq_add_mul_sub ((-(I.fn .csc (e + f * x) * (I.fn .csc (e + f * x) - 1) * (I.fn .csc
      (e + f * x) + 1))) / ((a + b * I.fn .csc (e + f * x)) * (a * I.fn .csc
      (e + f * x) + b) ^ 2)) hq1 ?_
  have hn2 : b + a * I.fn .csc (e + f * x) ≠ 0 := fun h => (fun h => mul_ne_zero H2 H6
      (by linear_combination (1) * b * h + 1 * hq1))
    (show a * I.fn .csc (e + f * x) + b = 0 by linear_combination h)
  rw [show a * I.fn .csc (e + f * x) + b = b + a * I.fn .csc (e + f * x) by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.fn .cot (e + f * x) = X2 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_real : rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.HoldsForAllExponents .real :=
    (rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_complex : rubi04_05_01_02Rule008CscOverLinearInCscClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    (rubi04_05_01_02Rule008CscOverLinearInCscClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction_holds_complex : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction_holds_real : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction, rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule007CscTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents
