module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.var "b"))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.int 4) (.var "a")) (.app2 .mul (.int 3) (.var "b"))))) (.var "x")) (.pow (.int 8) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.var "b")) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.int 4) (.var "a")) (.app2 .mul (.int 3) (.var "b")))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 8) (.var "f")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 3))) (.pow (.app2 .mul (.int 4) (.var "f")) (.int (-1)))))
  independent := ["a", "b", "e", "f", "A", "B"]
  conditions := [.ne (.app2 .mul (.int 8) (.var "f")) (.int 0)]
  priority := 12654
  description := "RUBI 4.1.7 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:1" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_01_07.zpow_add_one_of_ne_zero_or_nonneg {𝕜 : Type} [Field 𝕜] (A : 𝕜) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) :
    A ^ (k + 1) = A ^ k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_succ]

theorem rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.conditions rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.body
    rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.result
  intro env hc t _
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 8) (.var "f")) (.int 0)) (by simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have iv8 : intValue? (8 : ℝ) = some 8 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some 4 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_three, hf]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.result) =
        fun w => (4 * env "A" * (2 * env "a" + env "b") +
            env "B" * (4 * env "a" + 3 * env "b")) * w * 8⁻¹ +
          (-(4 * env "A" * env "b" + env "B" * (4 * env "a" + 3 * env "b"))) *
            Real.cos (env "e" + env "f" * w) * Real.sin (env "e" + env "f" * w) *
            (8 * env "f")⁻¹ +
          (-(env "b" * env "B")) * Real.cos (env "e" + env "f" * w) *
            Real.sin (env "e" + env "f" * w) ^ 3 * (4 * env "f")⁻¹ := by
      funext w; simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_three]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t) ^ 2) *
          (env "A" + env "B" * Real.sin (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    rw [hfun, hE]
    have hl := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hs := (Real.hasDerivAt_sin _).comp t hl
    have hc' := (Real.hasDerivAt_cos _).comp t hl
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      (((hc'.const_mul _).mul hs).mul_const _) |>.add
      (((hc'.const_mul _).mul (hs.pow 3)).mul_const _)).congr_deriv ?_
    have hSC := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    simp only [Pi.pow_apply, Function.comp_apply]
    generalize Real.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hSC ⊢
    field_simp
    push_cast
    linear_combination (-4 * (4 * env "A" * env "b" + 6 * env "B" * S ^ 2 * env "b" +
      4 * env "B" * env "a" + 3 * env "B" * env "b")) * hSC

theorem rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.conditions rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.body
    rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.result
  intro env hc t _
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 8) (.var "f")) (.int 0)) (by simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_three, hf]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.result) =
        fun w => (4 * env "A" * (2 * env "a" + env "b") +
            env "B" * (4 * env "a" + 3 * env "b")) * w * 8⁻¹ +
          (-(4 * env "A" * env "b" + env "B" * (4 * env "a" + 3 * env "b"))) *
            Complex.cos (env "e" + env "f" * w) * Complex.sin (env "e" + env "f" * w) *
            (8 * env "f")⁻¹ +
          (-(env "b" * env "B")) * Complex.cos (env "e" + env "f" * w) *
            Complex.sin (env "e" + env "f" * w) ^ 3 * (4 * env "f")⁻¹ := by
      funext w; simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_three]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ^ 2) *
          (env "A" + env "B" * Complex.sin (env "e" + env "f" * t) ^ 2) := by
      simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    have hl := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hs := (Complex.hasDerivAt_sin _).comp t hl
    have hc' := (Complex.hasDerivAt_cos _).comp t hl
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      (((hc'.const_mul _).mul hs).mul_const _) |>.add
      (((hc'.const_mul _).mul (hs.pow 3)).mul_const _)).congr_deriv ?_
    have hSC := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    simp only [Pi.pow_apply, Function.comp_apply]
    generalize Complex.sin (env "e" + env "f" * t) = S at hSC ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hSC ⊢
    field_simp
    push_cast
    linear_combination (-4 * (4 * env "A" * env "b" + 6 * env "B" * S ^ 2 * env "b" +
      4 * env "B" * env "a" + 3 * env "B" * env "b")) * hSC

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedForm_holds_complex_integer_exponents : rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 8) (.var "f")) (.int 0))]
    (by simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedForm, rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedForm_holds_real_integer_exponents : rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 8) (.var "f")) (.int 0))]
    (by simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedForm, rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_07Rule001TwoFactorsOfQuadraticBinomialInSinClosedFormNondegenerate_holds_real_integer_exponents
