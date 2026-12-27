module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 2))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13025
  description := "RUBI 4.1.5 #6"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:6" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn3_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" * Real.cos ((env "c" + (env "d" * w)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em2] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m + 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((env "b" * Real.cos ((env "c" + (env "d" * w)))) +
            (((-1) * env "a") * Real.sin ((env "c" + (env "d" * w))))) *
            (((env "a" * Real.cos ((env "c" + (env "d" * w)))) +
            (env "b" * Real.sin ((env "c" + (env "d" * w)))))) ^ (m + 1)) *
            (((env "d" * (env "n" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((env "n" + 2) * (((env "n" + 1) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m) := by
      simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Real.sin ((env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "a"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "d" * (env "n" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
      generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      linear_combination (env "a"^2 + env "b"^2) * hP
    · have hdm : ((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Real.sin ((env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ m =
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Real.sin ((env "c" + (env "d" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m + 1) =
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Real.sin ((env "c" + (env "d" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m + 2) =
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Real.sin ((env "c" + (env "d" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1, e2]
      generalize (((env "a" * Real.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Real.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
      generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      linear_combination (C*env "a"^3*env "d"*P*((m : ℤ) : ℝ) + C*env "a"^3*env "d"*P +
          C*env "a"*env "b"^2*env "d"*P*((m : ℤ) : ℝ) + C*env "a"*env "b"^2*env "d"*P +
          env "a"^2*env "b"*env "d"*P*S*((m : ℤ) : ℝ) + env "a"^2*env "b"*env "d"*P*S +
          env "b"^3*env "d"*P*S*((m : ℤ) : ℝ) + env "b"^3*env "d"*P*S) * hP

theorem rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn3_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" * Complex.cos ((env "c" + (env "d" * w)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em2] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m + 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((env "b" * Complex.cos ((env "c" + (env "d" * w)))) +
            (((-1) * env "a") * Complex.sin ((env "c" + (env "d" * w))))) *
            (((env "a" * Complex.cos ((env "c" + (env "d" * w)))) +
            (env "b" * Complex.sin ((env "c" + (env "d" * w)))))) ^ (m + 1)) *
            (((env "d" * (env "n" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) +
            ((env "n" + 2) * (((env "n" + 1) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m) := by
      simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Complex.sin ((env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (((-1) * env "a"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "d" * (env "n" + 1)) * ((env "a") ^ 2 + (env "b") ^ 2)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
      generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      linear_combination (env "a"^2 + env "b"^2) * hP
    · have hdm : ((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
        (env "b" * Complex.sin ((env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ m =
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m + 1) =
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m + 2) =
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) *
          (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
            (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1, e2]
      generalize (((env "a" * Complex.cos ((env "c" + (env "d" * t)))) +
          (env "b" * Complex.sin ((env "c" + (env "d" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
      generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
      field_simp
      linear_combination (C*env "a"^3*env "d"*P*((m : ℤ) : ℂ) + C*env "a"^3*env "d"*P +
          C*env "a"*env "b"^2*env "d"*P*((m : ℤ) : ℂ) + C*env "a"*env "b"^2*env "d"*P +
          env "a"^2*env "b"*env "d"*P*S*((m : ℤ) : ℂ) + env "a"^2*env "b"*env "d"*P*S +
          env "b"^3*env "d"*P*S*((m : ℤ) : ℂ) + env "b"^3*env "d"*P*S) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.5 #6: raising `n` by 2. -/
theorem rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_add
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_neg)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a * I.cos (c + d * v) + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).fun_add ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  have hsc3 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : a * cs1 + b * sn1 = z1 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions whose integrand is a monomial in two functions -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction, rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction, rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction, rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction, rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_05Rule006PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_05Rule006PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents
