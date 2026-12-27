module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12862
  description := "RUBI 4.1.0.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:1" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.conditions rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "m" + env "n") + 2 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_3 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body →
      (m < 0 → (env "a" * Real.sin ((env "e" + (env "f" * w)))) ≠ 0) ∧
          (k < 0 → (env "b" * Real.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, emm1, emk1,
        Toolkit.intValue_real_neg_one] at h hn2_0 hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result) =
            fun w => ((((env "a" * Real.sin ((env "e" + (env "f" * w))))) ^ (m + 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * w))))) ^ (k + 1)) *
            ((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, eval, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body =
        ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m) *
        ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k) := by
      simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "b" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hr0c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 2 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr0
    have hn2_3c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (1) * hP + (-S^2) * hr0c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "b" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*Pk) * hP + (-C*Pk*S^2) * hr0c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (Pm*S*((m : ℤ) : ℝ) + Pm*S) * hP + (-Pm*S^3) * hr0c
      · have hdmm : (env "a" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Real.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "b" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize ((env "b" * Real.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*env "a"*env "b"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            C*env "a"*env "b"*env "f"*Pk*Pm*S) * hP + (-C*env "a"*env "b"*env "f"*Pk*Pm*S^3) * hr0c

set_option maxHeartbeats 1000000 in
theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.conditions rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "m" + env "n") + 2 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate])
  have hn2_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_3 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body →
      (m < 0 → (env "a" * Complex.sin ((env "e" + (env "f" * w)))) ≠ 0) ∧
          (k < 0 → (env "b" * Complex.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, emm1, emk1,
        Toolkit.intValue_complex_neg_one] at h hn2_0 hn2_1 hn2_2 hn2_3 ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result) =
            fun w => ((((env "a" * Complex.sin ((env "e" + (env "f" * w))))) ^ (m + 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * w))))) ^ (k + 1)) *
            ((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹) := by
      funext w
      simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body =
        ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m) *
        ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k) := by
      simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "b" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "a")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((((env "a" * env "b") * env "f") * (env "m" + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hr0c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 2 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr0
    have hn2_3c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_3
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (1) * hP + (-S^2) * hr0c
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "b" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*Pk) * hP + (-C*Pk*S^2) * hr0c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (Pm*S*((m : ℤ) : ℂ) + Pm*S) * hP + (-Pm*S^3) * hr0c
      · have hdmm : (env "a" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ m =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) *
            ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "b" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ k =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 1) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k + 2) =
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) *
            ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) = Pm
        generalize ((env "b" * Complex.cos ((env "e" + (env "f" * t))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (C*env "a"*env "b"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            C*env "a"*env "b"*env "f"*Pk*Pm*S) * hP + (-C*env "a"*env "b"*env "f"*Pk*Pm*S^3) * hr0c

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm
  _root_.OSR.Rubi.rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #1: closed form. -/
theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.conditions
      rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.body
      rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hb1p.self_of_nhds
    (hs.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v))
    hb2p.self_of_nhds (hc.const_mul _))).mul_const _).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hb10 hb20
  grind

theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_real : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_off_all_cuts : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_complex : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm_holds_complex_integer_exponents : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm, rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm_holds_complex : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm, rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm_holds_real : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm, rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm_holds_real_integer_exponents : rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm, rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedFormNondegenerate_holds_real_integer_exponents
