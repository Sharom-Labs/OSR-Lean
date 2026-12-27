module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:30"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int (-1))))
  independent := ["b", "c", "d", "e", "B", "C", "n"]
  conditions := [.ne (.var "n") (.int (-1)),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0)]
  priority := 12909
  description := "RUBI 4.1.6 #30"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:30" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#30"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.conditions rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.body
    rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.result
  intro env hc t hF
  have hn1 : (env "b") ^ 2 + (env "c") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate])
  have hr2 : (env "b" * env "B") + (env "c" * env "C") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.body →
      (m < 0 → ((env "b" * Real.cos ((env "d" + (env "e" * w)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.result) =
            fun w => ((((env "c" * env "B") + (((-1) * env "b") * env "C")) *
            (((env "b" * Real.cos ((env "d" + (env "e" * w)))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) * ((env "b") ^ 2 + (env "c") ^ 2)))⁻¹) := by
      funext w
      simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.body =
        ((env "B" * Real.cos ((env "d" + (env "e" * t)))) +
        (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((hasDerivAt_const t (((env "c" * env "B") +
        (((-1) * env "b") * env "C")))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) (((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * ((env "b") ^ 2 + (env "c") ^ 2)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (0) * hP + (-C*env "b" - env "c"*S) * hr2
    · have hdm : ((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "b" * Real.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "b"^3*env "e"*P*((m : ℤ) : ℝ) -
          env "B"*env "b"^3*env "e"*P - env "C"*env "b"^2*env "c"*env "e"*P*((m : ℤ) : ℝ) -
          env "C"*env "b"^2*env "c"*env "e"*P) * hP +
          (-2*C*env "b"*env "c"*env "e"*P*S*((m : ℤ) : ℝ) - 2*C*env "b"*env "c"*env "e"*P*S +
          env "b"^2*env "e"*P*S^2*((m : ℤ) : ℝ) + env "b"^2*env "e"*P*S^2 -
          env "b"^2*env "e"*P*((m : ℤ) : ℝ) - env "b"^2*env "e"*P -
          env "c"^2*env "e"*P*S^2*((m : ℤ) : ℝ) - env "c"^2*env "e"*P*S^2) * hr2

theorem rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.conditions rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.body
    rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.result
  intro env hc t hF
  have hn1 : (env "b") ^ 2 + (env "c") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate])
  have hr2 : (env "b" * env "B") + (env "c" * env "C") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.body →
      (m < 0 → ((env "b" * Complex.cos ((env "d" + (env "e" * w)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h hn1 hn3_0 hn3_1 ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.result) =
            fun w => ((((env "c" * env "B") + (((-1) * env "b") * env "C")) *
            (((env "b" * Complex.cos ((env "d" + (env "e" * w)))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) * ((env "b") ^ 2 + (env "c") ^ 2)))⁻¹) := by
      funext w
      simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.body =
        ((env "B" * Complex.cos ((env "d" + (env "e" * t)))) +
        (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((hasDerivAt_const t (((env "c" * env "B") +
        (((-1) * env "b") * env "C")))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) (((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * ((env "b") ^ 2 + (env "c") ^ 2)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (0) * hP + (-C*env "b" - env "c"*S) * hr2
    · have hdm : ((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "b" * Complex.cos ((env "d" + (env "e" * t)))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "b"^3*env "e"*P*((m : ℤ) : ℂ) -
          env "B"*env "b"^3*env "e"*P - env "C"*env "b"^2*env "c"*env "e"*P*((m : ℤ) : ℂ) -
          env "C"*env "b"^2*env "c"*env "e"*P) * hP +
          (-2*C*env "b"*env "c"*env "e"*P*S*((m : ℤ) : ℂ) - 2*C*env "b"*env "c"*env "e"*P*S +
          env "b"^2*env "e"*P*S^2*((m : ℤ) : ℂ) + env "b"^2*env "e"*P*S^2 -
          env "b"^2*env "e"*P*((m : ℤ) : ℂ) - env "b"^2*env "e"*P -
          env "c"^2*env "e"*P*S^2*((m : ℤ) : ℂ) - env "c"^2*env "e"*P*S^2) * hr2

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.6 #30: closed form. -/
theorem rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.conditions
      rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.body rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "B" = B, env "C" = C, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, he1, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => b * I.cos (d + e * v) + c * I.sin (d + e * v))
    hd1.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).const_mul _).mul_const _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 hp1
  generalize P.pow (b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : b * cs1 + c * sn1 = z1 at *
  generalize hw1 : b ^ 2 + c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_real : rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_off_all_cuts : rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_complex : rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm_holds_complex_integer_exponents : rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0))]
    (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm, rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm_holds_complex : rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0))]
    (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm, rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm_holds_real : rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0))]
    (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm, rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm_holds_real_integer_exponents : rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2)))) (.int 0))]
    (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm, rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule036LinearInCosAndSinTimesPowerOfLinearInCosAndSinClosedFormNondegenerate_holds_real_integer_exponents
