module

public import OSR.Calculus
public import OSR.Rubi.Chapter06.Section06_01_13.StatedRules001To024
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9735
  description := "RUBI 6.1.13 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:10" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#10"

/-- integration.rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9811
  description := "RUBI 6.1.13 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:9" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#9"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.result) = fun w => env "e" *
            Real.cosh (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ +
            -((env "b" * env "e" - 2 * env "c" * env "d") * (2 * env "c")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := (Real.hasDerivAt_cosh _).comp t (hasDerivAt_quadratic_trinomial (env "a") (env "b") (env "c") t)
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

theorem rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate.result) = fun w => env "e" *
            Complex.cosh (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ +
            -((env "b" * env "e" - 2 * env "c" * env "d") * (2 * env "c")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := (Complex.hasDerivAt_cosh _).comp t (hasDerivAt_quadratic_trinomial (env "a") (env "b") (env "c") t)
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

theorem rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.result) = fun w => env "e" *
            Real.sinh (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ +
            -((env "b" * env "e" - 2 * env "c" * env "d") * (2 * env "c")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := (Real.hasDerivAt_sinh _).comp t (hasDerivAt_quadratic_trinomial (env "a") (env "b") (env "c") t)
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    field_simp
    ring

theorem rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      True := by
    intro w h
    trivial
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h ⊢
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate.result) = fun w => env "e" *
            Complex.sinh (env "a" + env "b" * w + env "c" * w ^ 2) * (2 * env "c")⁻¹ +
            -((env "b" * env "e" - 2 * env "c" * env "d") * (2 * env "c")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hX := (Complex.hasDerivAt_sinh _).comp t (hasDerivAt_quadratic_trinomial (env "a") (env "b") (env "c") t)
    refine (((hX.const_mul _).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    field_simp
    ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy, rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents
