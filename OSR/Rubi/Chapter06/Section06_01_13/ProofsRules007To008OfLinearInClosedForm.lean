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

/-- integration.rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9809
  description := "RUBI 6.1.13 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:7" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#7"

/-- integration.rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9810
  description := "RUBI 6.1.13 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:8" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#8"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.conditions rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.body
    rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.result
  intro env hc t _
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "e" + -1 * 2 * env "c" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * Real.cosh (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ := by
      funext w; simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * Real.sinh (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    rw [hfun, hE]
    refine ((((Real.hasDerivAt_cosh _).comp t (hasDerivAt_quadratic_trinomial _ _ _ t)).const_mul
      (env "e")).mul_const _).congr_deriv ?_
    generalize Real.sinh (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination S * hrel

theorem rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.conditions rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.body
    rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.result
  intro env hc t _
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "e" + -1 * 2 * env "c" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hcz]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * Complex.cosh (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ := by
      funext w; simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * Complex.sinh (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    refine ((((Complex.hasDerivAt_cosh _).comp t (hasDerivAt_quadratic_trinomial _ _ _ t)).const_mul
      (env "e")).mul_const _).congr_deriv ?_
    generalize Complex.sinh (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination S * hrel

theorem rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.conditions rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.body
    rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.result
  intro env hc t _
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "e" + -1 * 2 * env "c" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * Real.sinh (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ := by
      funext w; simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * Real.cosh (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    rw [hfun, hE]
    refine ((((Real.hasDerivAt_sinh _).comp t (hasDerivAt_quadratic_trinomial _ _ _ t)).const_mul
      (env "e")).mul_const _).congr_deriv ?_
    generalize Real.cosh (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination S * hrel

theorem rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.conditions rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.body
    rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.result
  intro env hc t _
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" * env "e" + -1 * 2 * env "c" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hcz]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.result) =
        fun w => env "e" * Complex.sinh (env "a" + env "b" * w + env "c" * w ^ 2) *
          (2 * env "c")⁻¹ := by
      funext w; simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * Complex.cosh (env "a" + env "b" * t + env "c" * t ^ 2) := by
      simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    refine ((((Complex.hasDerivAt_sinh _).comp t (hasDerivAt_quadratic_trinomial _ _ _ t)).const_mul
      (env "e")).mul_const _).congr_deriv ?_
    generalize Complex.cosh (env "a" + env "b" * t + env "c" * t ^ 2) = S
    field_simp
    linear_combination S * hrel

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm_holds_complex_integer_exponents : rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm, rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm_holds_real_integer_exponents : rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm, rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule007LinearTimesSinhOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm_holds_complex_integer_exponents : rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm, rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm_holds_real_integer_exponents : rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm, rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule008LinearTimesCoshOfQuadraticClosedFormNondegenerate_holds_real_integer_exponents
