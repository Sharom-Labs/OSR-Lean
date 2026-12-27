module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "n") (.int 2))) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "n") (.int 2))) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)]
  priority := 12816
  description := "RUBI 4.1.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:14" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * (env "n" + 1)) +
        ((((-1) * env "b") * (env "n" + 2)) * Real.cos ((env "d" + (env "e" * t))))) +
        ((((-1) * env "c") * (env "n" + 2)) * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((((-1) * env "c") * Real.cos ((env "d" + (env "e" * w)))) +
            (env "b" * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "c"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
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
      linear_combination (-env "b"^2 - env "c"^2) * hP
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "b"^3*env "e"*P*((m : ℤ) : ℝ) - C*env "b"^3*env "e"*P -
          C*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) - C*env "b"*env "c"^2*env "e"*P -
          env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℝ) - env "a"*env "b"^2*env "e"*P -
          env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℝ) - env "a"*env "c"^2*env "e"*P -
          env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℝ) - env "b"^2*env "c"*env "e"*P*S -
          env "c"^3*env "e"*P*S*((m : ℤ) : ℝ) - env "c"^3*env "e"*P*S) * hP

theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn0v : ((env "a") ^ 2 + -(env "b") ^ 2) + -(env "c") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
  have hn3_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate])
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
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn3_0 hn3_1 ⊢
    tauto
  · simp only [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" * (env "n" + 1)) +
        ((((-1) * env "b") * (env "n" + 2)) * Complex.cos ((env "d" + (env "e" * t))))) +
        ((((-1) * env "c") * (env "n" + 2)) * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((((-1) * env "c") * Complex.cos ((env "d" + (env "e" * w)))) +
            (env "b" * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m + 1)) *
            (((env "e" * (env "n" + 1)) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) +
            (1 * (((env "n" + 1) *
            (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹) * Φ "I1" w :=
            by
      funext w
      simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body =
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "c"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "e" * (env "n" + 1)) * (((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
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
      linear_combination (-env "b"^2 - env "c"^2) * hP
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-C*env "b"^3*env "e"*P*((m : ℤ) : ℂ) - C*env "b"^3*env "e"*P -
          C*env "b"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) - C*env "b"*env "c"^2*env "e"*P -
          env "a"*env "b"^2*env "e"*P*((m : ℤ) : ℂ) - env "a"*env "b"^2*env "e"*P -
          env "a"*env "c"^2*env "e"*P*((m : ℤ) : ℂ) - env "a"*env "c"^2*env "e"*P -
          env "b"^2*env "c"*env "e"*P*S*((m : ℤ) : ℂ) - env "b"^2*env "c"*env "e"*P*S -
          env "c"^3*env "e"*P*S*((m : ℤ) : ℂ) - env "c"^3*env "e"*P*S) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.6 #14: raising `n` by 1. -/
theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (d + e * x) + c * I.sin (d + e * x)) (n + 1)
    :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hd1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = P.pow
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n *
    (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W2 at *
  have hsc2 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : a ^ 2 + -b ^ 2 + -c ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))))) (.int 0))]
    (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction, rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h1 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_06Rule020PowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule020PowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents
