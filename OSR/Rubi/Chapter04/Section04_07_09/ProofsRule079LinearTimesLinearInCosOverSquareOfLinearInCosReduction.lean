module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:77"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "d")) (.int 0)]
  priority := 10617
  description := "RUBI 4.7.9 #77"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:77" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#77"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.conditions rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.body
    rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.result rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.body →
      env "a" + env "b" * Real.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Real.sin (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Real.cos (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Real.cos (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.conditions rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.body
    rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.result rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.body →
      env "a" + env "b" * Complex.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate.result) = fun w => env "B" * (env "e" + env "f" * w) *
            Complex.sin (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Complex.cos (env "c" + env "d" * w))⁻¹) + -(env "B") * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Complex.cos (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy.conditions rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy.body
        rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy.result rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "A" = halfImaginaryUnit, env "B" = B, env "c" = c, env "d" = d,
      env "a" = a, env "b" = b at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : halfImaginaryUnit = B * b / a := (eq_div_iff (H5)).2 (by linear_combination hq1)
  have hn1 : a + b * I.cos (c + d * x) ≠ 0 := fun h => hF (by
      linear_combination (a + b * I.cos (c + d * x)) * h)
  have hn2 : a + b * I.cos (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨hn2, ⟨mul_ne_zero (mul_ne_zero (H5) (H4)) (hn2), mul_ne_zero (H5) (H4)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((B * b * (e + f * x)) / (a * (a + b * I.cos (c + d * x)) ^ 2))
      (L.fn.cos_sq_eq (c + d * x)) ?_
  generalize I.cos (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy_holds_real : rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy_holds_complex : rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy_holds_complex_integer_exponents : rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy, rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy_holds_real_integer_exponents : rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy, rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_09Rule079LinearTimesLinearInCosOverSquareOfLinearInCosReductionListCopyNondegenerate_holds_real_integer_exponents
