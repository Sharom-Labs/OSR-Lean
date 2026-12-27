module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:75"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "f")) (.int 0)]
  priority := 13711
  description := "RUBI 4.5.1.2 #75"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:75" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#75"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "f")) (.int (-1)))) (rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have idx0 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6

  have guard0 := hcs (rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6] at guard0
  have guard1 := hcs (rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate])
  norm_num [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6] at h0
  repeat' casesm* _ ∧ _
  have radicandPos : 0 < env "a"+env "b"*RealFunctions.csc (env "e"+env "f"*t) := by
    by_contra! hn
    have hz := Real.sqrt_eq_zero_of_nonpos hn
    grind -ring
  have rootNZ := ne_of_gt (Real.sqrt_pos.2 radicandPos)
  have rootSq := Real.sq_sqrt radicandPos.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, idx0, idx1, idx2, idx3, idx4, idx5, idx6]
  all_goals try solve | grind -ring (splits := 5)
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.conditions rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.body
        rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.result rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero a b e f x H2 hn3
      (L.fn.csc_ne _ H5)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨H6, ⟨H6, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨⟨⟨⟨H6, H7⟩, mul_ne_zero (H3) (H2)⟩, mul_ne_zero
      (by norm_num) (H3)⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H6 rfl, fun _ => hn5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b * I.cos (e + f * x) * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc
      (e + f * x)) 2) / (2 * a * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_csc (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((I.root (a + b * I.fn .csc (e + f * x)) 2) / a) (L.fn.sin_csc
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((b * I.fn .csc (e + f * x) ^ 2 * I.root (a + b * I.fn .csc
      (e + f * x)) 2) / (2 * a * (a + b * I.fn .csc (e + f * x)))) (L.fn.cos_sq_eq_one_sub_inv_csc_sq (e + f * x)) ?_
  have hs1 := L.root_sq _ H7
  refine eq_of_eq_add_mul_sub ((2 * a + b * I.fn .csc (e + f * x) ^ 3 + b * I.fn .csc (e + f * x)) /
      (2 * a * I.fn .csc (e + f * x) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.sin (e + f * x) = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize I.fn .cot (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_real : rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.HoldsForAllExponents .real :=
    rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_complex : rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "f")) (.int 0))]
    (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy, rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule076OneOverProductOfCscAndSqrtOfLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents
