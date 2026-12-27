module

public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.var "x")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13105
  description := "RUBI 4.1.2.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:1" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.conditions rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.body
    rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.result
  intro env hc t _
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hf]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.result) =
        fun w => (2 * env "a" * env "c" + env "b" * env "d") * w * 2⁻¹ +
          (-(env "b" * env "c" + env "a" * env "d")) * Real.cos (env "e" + env "f" * w) *
            (env "f")⁻¹ +
          (-(env "b" * env "d")) * Real.cos (env "e" + env "f" * w) *
            Real.sin (env "e" + env "f" * w) * (2 * env "f")⁻¹ := by
      funext w; simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) *
          (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) := by
      simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real]
    rw [hfun, hE]
    have hl := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Real.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    simp only [Function.comp_apply]
    generalize Real.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" * env "d")) * hSC

theorem rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.conditions rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.body
    rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.result
  intro env hc t _
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hf]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.result) =
        fun w => (2 * env "a" * env "c" + env "b" * env "d") * w * 2⁻¹ +
          (-(env "b" * env "c" + env "a" * env "d")) * Complex.cos (env "e" + env "f" * w) *
            (env "f")⁻¹ +
          (-(env "b" * env "d")) * Complex.cos (env "e" + env "f" * w) *
            Complex.sin (env "e" + env "f" * w) * (2 * env "f")⁻¹ := by
      funext w; simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) *
          (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) := by
      simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex]
    rw [hfun, hE]
    have hl := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Complex.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    simp only [Function.comp_apply]
    generalize Complex.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" * env "d")) * hSC

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedForm_holds_complex_integer_exponents : rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedForm, rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate]) (by simp)
    rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedForm_holds_real_integer_exponents : rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedForm, rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate]) (by simp)
    rubi04_01_02_01Rule001TwoFactorsOfLinearInSinClosedFormNondegenerate_holds_real_integer_exponents
