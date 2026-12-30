module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 13016
  description := "RUBI 4.1.2.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:16" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body
    rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr2 : ((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "m" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  have hn3_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one] at h hn0 hn3_0 hn3_1 hda hdb ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result) =
            fun w => (((((-1) * env "d") * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body =
        ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (((-1) *
        env "d"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : ((env "a" * env "d") * ((m : ℤ) : ℝ)) +
        ((env "b" * env "c") * (((m : ℤ) : ℝ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hr2
    have hn3_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hdb ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hda ?_
      linear_combination (-env "a"*env "b"*env "d"*env "f"*Pm*((m : ℤ) : ℝ)) * hP +
          (-env "c"*env "f"*Pm*((m : ℤ) : ℝ) - env "c"*env "f"*Pm) * hr1 +
          (-env "a"*env "f"*Pm*S - env "b"*env "f"*Pm) * hr2c

set_option maxHeartbeats 1000000 in
theorem rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body
    rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr2 : ((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "m" + 1)) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate])
  have hn3_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn0 hn3_0 hn3_1 hda hdb ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result) =
            fun w => (((((-1) * env "d") * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "f" * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body =
        ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (((-1) *
        env "d"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hr2c : ((env "a" * env "d") * ((m : ℤ) : ℂ)) +
        ((env "b" * env "c") * (((m : ℤ) : ℂ) + 1)) - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hr2
    have hn3_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hdb ?_
      linear_combination (0) * hP + (0) * hr1 + (-1) * hr2c
    · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdmm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdmm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdmm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0m]
      generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      refine mul_left_cancel₀ hda ?_
      linear_combination (-env "a"*env "b"*env "d"*env "f"*Pm*((m : ℤ) : ℂ)) * hP +
          (-env "c"*env "f"*Pm*((m : ℤ) : ℂ) - env "c"*env "f"*Pm) * hr1 +
          (-env "a"*env "f"*Pm*S - env "b"*env "f"*Pm) * hr2c

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #16: closed form. -/
theorem rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions
      rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.body
      rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, he2, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).congr_deriv ?_
  try simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hb10
    grind

theorem rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_real : rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_complex : rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The original tests already imply the nonzero written divisor. -/
theorem rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm_holds_real :
    rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsOffAllCuts.real_of_implied_conditions
    (r := rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm) (cs := rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate.conditions) ?_ ?_
  · intro env h c hc
    simp only [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h _ (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
    · exact h _ (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
    · exact h _ (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
    · have hf := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
      have ha := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
      have hd := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
      have he := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real] at hf ha hd he ⊢
      refine ⟨hf, fun hz => ?_⟩
      have hm : env "m" = -1 := by linear_combination hz
      rw [hm] at he
      simp at he
      exact he.elim ha hd
  · exact rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_real

/-- The original tests already imply the nonzero written divisor. -/
theorem rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm_holds_complex :
    rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm.HoldsForAllExponents .complex := by
  intro env h
  refine rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate_holds_complex env ?_
  intro c hc
  simp only [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact h _ (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
  · exact h _ (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
  · exact h _ (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
  · have hf := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
    have ha := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
    have hd := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
    have he := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm])
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex] at hf ha hd he ⊢
    refine ⟨hf, fun hz => ?_⟩
    have hm : env "m" = -1 := by linear_combination hz
    rw [hm] at he
    simp at he
    exact he.elim ha hd

end

end OSR.Rubi
