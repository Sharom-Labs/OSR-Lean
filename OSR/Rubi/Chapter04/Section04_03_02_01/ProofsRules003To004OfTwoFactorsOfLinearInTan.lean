module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Tangent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.var "x")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12690
  description := "RUBI 4.3.2.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:3" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#3"

/-- integration.rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.var "x")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "I1")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12830
  description := "RUBI 4.3.2.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:4" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.conditions rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body
    rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.result
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "c" + env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a")
      (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simpa [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, Defined, eval, FieldInterpretation.real] using h
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hf, hD w hw]
  · have hC := hD t hF.self_of_nhds
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.result) =
        fun w => (env "a" * env "c" - env "b" * env "d") * w +
          env "b" * env "d" * Real.tan (env "e" + env "f" * w) * (env "f")⁻¹ := by
      funext w; simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]; ring_nf; simp
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body =
        (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) *
          (env "c" + env "d" * Real.tan (env "e" + env "f" * t)) := by
      simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, eval, FieldInterpretation.real]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).const_mul _).add ((((Real.hasDerivAt_tan hC).comp t
      (hasDerivAt_const_add_mul_variable _ _ t)).const_mul (env "b" * env "d")).mul_const _)).congr_deriv ?_
    have hSC := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rw [Real.tan_eq_sin_div_cos]
    generalize Real.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hSC hC ⊢
    field_simp
    linear_combination (-(env "b" * env "d")) * hSC - S * C * hrel

theorem rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.conditions rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body
    rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.result
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "c" + env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a")
      (.var "d"))) (.int 0)) (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simpa [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex] using h
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hf, hD w hw]
  · have hC := hD t hF.self_of_nhds
    have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.result) =
        fun w => (env "a" * env "c" - env "b" * env "d") * w +
          env "b" * env "d" * Complex.tan (env "e" + env "f" * w) * (env "f")⁻¹ := by
      funext w; simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]; ring_nf; simp
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate.body =
        (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) *
          (env "c" + env "d" * Complex.tan (env "e" + env "f" * t)) := by
      simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate, eval, FieldInterpretation.complex]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).const_mul _).add ((((Complex.hasDerivAt_tan hC).comp t
      (hasDerivAt_const_add_mul_variable _ _ t)).const_mul (env "b" * env "d")).mul_const _)).congr_deriv ?_
    have hSC := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rw [Complex.tan_eq_sin_div_cos]
    generalize Complex.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hSC hC ⊢
    field_simp
    linear_combination (-(env "b" * env "d")) * hSC - S * C * hrel

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.result) = fun w => (env "a" * env "c" - env "b" * env "d") * w +
            env "b" * env "d" * Real.tan (env "e" + env "f" * w) * (env "f")⁻¹ +
            (env "b" * env "c" + env "a" * env "d") * Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t h0
    refine ((((hasDerivAt_id t).const_mul _).add ((hT.const_mul _).mul_const _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

theorem rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.body
    rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate.result) = fun w => (env "a" * env "c" - env "b" * env "d") * w +
            env "b" * env "d" * Complex.tan (env "e" + env "f" * w) * (env "f")⁻¹ +
            (env "b" * env "c" + env "a" * env "d") * Φ "I1" w := by
      funext w
      simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t h0
    refine ((((hasDerivAt_id t).const_mul _).add ((hT.const_mul _).mul_const _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm_holds_complex_integer_exponents : rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm, rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate]) (by simp)
    rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm_holds_real_integer_exponents : rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedForm, rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate]) (by simp)
    rubi04_03_02_01Rule003TwoFactorsOfLinearInTanClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction, rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate) rfl []
    (by simp [rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReduction, rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate]) (by simp)
    rubi04_03_02_01Rule004TwoFactorsOfLinearInTanReductionNondegenerate_holds_real_integer_exponents
