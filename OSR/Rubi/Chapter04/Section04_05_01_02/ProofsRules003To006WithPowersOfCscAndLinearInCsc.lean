module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To016WithPowersOfCscAndLinearInCsc
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13356
  description := "RUBI 4.5.1.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:3" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#3"

/-- integration.rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 3)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 13512
  description := "RUBI 4.5.1.2 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:4" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.conditions rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.body
    rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.result rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc] at h
    tauto
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).1]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, (hD w hw).1, (hD w hw).2]
  · filter_upwards with w
    simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.sin (env "e" + env "f" * t))⁻¹ *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.result) =
        fun w => (env "b")⁻¹ * Φ "I1" w + -(env "a" * (env "b")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate.body =
        ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    rw [show env "a" + env "b" * S⁻¹ = (env "a" * S + env "b") / S by field_simp] at hq0 ⊢
    have hq1 : env "a" * S + env "b" ≠ 0 := by
      intro h0; apply hq0; rw [h0, zero_div]
    generalize hE : env "a" * S + env "b" = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.conditions rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.body
    rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.result rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "f")) (.int 0)) (by simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hW
  have hf : env "f" ≠ 0 := right_ne_zero_of_mul hW
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
        env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_three, RealFunctions.csc] at h
    tauto
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc, (hD w hw).1, (hD w hw).2]
  · filter_upwards [hF] with w hw
    simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb, hf, (hD w hw).1]
  · simp only [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2 *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.result) =
        fun w => -Real.cot (env "e" + env "f" * w) * (env "b" * env "f")⁻¹ +
          -(env "a" * (env "b")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate.body =
        ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 3 *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_three, RealFunctions.csc]
    rw [hfun, hEF]
    refine (((Toolkit.hasDerivAt_real_cot_linear hs0).neg.mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    rw [show env "a" + env "b" * S⁻¹ = (env "a" * S + env "b") / S by field_simp] at hq0 ⊢
    have hq1 : env "a" * S + env "b" ≠ 0 := by
      intro h0; apply hq0; rw [h0, zero_div]
    generalize hE : env "a" * S + env "b" = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.conditions rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.body
        rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.result rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨H5, H5, H5, H6⟩, ⟨H3, H3⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_real : rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.HoldsForAllExponents .real :=
    rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_complex : rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.conditions rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.body
        rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.result rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  refine ⟨⟨H5, H5, H6⟩, ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H4)), mul_ne_zero (H3) (H1)⟩, H3⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H4)) rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((1) / b) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H4)) ?_
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.fn .cot (e + f * x) = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_real : rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.HoldsForAllExponents .real :=
    rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_complex : rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.body)
      rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.result rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨hq1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6, H7, H8⟩ := hF
  have hn1 : f * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root (a + b * I.fn .csc
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (H1) ((L.root_ne_zero H8 H5))
  refine ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H4)), ⟨H7, H8⟩, hn1⟩, fun _ => FunctionHasDerivativeAt.cot L.fn
      (L.fn.cot_of _ (L.fn.csc_ne _ H4)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H7 rfl, fun _ => H5⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b * (2 * a + b * I.fn .csc (e + f * x))) / (I.root (a + b * I.fn .csc
      (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H4)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((-I.fn .csc (e + f * x)) / I.root (a + b * I.fn .csc (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-I.fn .csc (e + f * x)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H5)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.fn .cot (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.heads rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.heads rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_05_01_02Rule006CscTimesSqrtOfLinearInCscClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy_holds_real_integer_exponents : rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopy, rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate]) (by simp)
    rubi04_05_01_02Rule003CscSquaredOverLinearInCscExpansionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "f")) (.int 0))]
    (by simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy, rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_01_02Rule004CscCubedOverLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents
