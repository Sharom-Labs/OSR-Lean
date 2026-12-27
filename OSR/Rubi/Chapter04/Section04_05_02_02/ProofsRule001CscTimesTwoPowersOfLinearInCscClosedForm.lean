module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 13771
  description := "RUBI 4.5.2.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:1" "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_real_integer_exponents : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.conditions rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.body
    rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "b" * env "c") + (env "a" * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr2 : (env "m" + env "n") + 1 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hn3 : (2 * env "m") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (2 * env "m") + 1 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn4_0 (by linear_combination (1) * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧
          (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹)) ≠ 0) := by
    intro w h
    simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc] at h ⊢
    try tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one,
        RealFunctions.csc] at h hn3 hn4_0 hn4_1 hn4_2 hdb ⊢
    try tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.result) =
            fun w => ((((env "b" *
            (Real.cos ((env "e" + (env "f" * w))) / Real.sin ((env "e" + (env "f" * w))))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (m)) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * w))))⁻¹))) ^ (k)) *
            (((env "a" * env "f") * ((2 * env "m") + 1)))⁻¹) := by
      funext w
      simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.body =
        ((Real.sin ((env "e" + (env "f" * t))))⁻¹ *
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m)) *
        ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k) := by
      simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkk, RealFunctions.csc]
    rw [hfun, hEF]
    obtain ⟨hs0, hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).div ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))) hs0)).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).inv hs0))))).mul (hasDerivAt_const t ((((env "a" * env "f") * ((2 * env "m") + 1)))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.inv_apply]
    have hr2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr2
    have hn3c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3
    have hn4_2c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "b") * hP + (0) * hr0 + (0) * hr1 + (-env "a"*S - env "b") * hr2c
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ k =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k + 1) =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k + 2) =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_0 ?_
        linear_combination (-env "a"*env "b"*env "c"*Pk*S -
            env "a"*env "b"*env "d"*Pk*((k : ℤ) : ℝ) - env "a"*env "b"*env "d"*Pk) * hP +
            (-env "a"*Pk*S + env "b"*Pk*S^2*((k : ℤ) : ℝ) - env "b"*Pk*((k : ℤ) : ℝ) -
            env "b"*Pk) * hr0 + (-env "c"*Pk*S^2) * hr1 +
            (-env "b"^2*env "c"*Pk*S^2 + env "b"^2*env "c"*Pk) * hr2c
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
            1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn3c (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (-env "a"*env "b"*Pm*S - env "b"^2*Pm*((m : ℤ) : ℝ) - env "b"^2*Pm) *
            hP + (0) * hr0 + (-2*Pm*S^2*((m : ℤ) : ℝ) - Pm*S^2) * hr1 +
            (-2*env "a"*env "b"*Pm*S - env "b"^2*Pm*S^2 - env "b"^2*Pm) * hr2c
      · have hdmm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ m =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 1) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m + 2) =
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹)) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ k =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k + 1) =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k + 2) =
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) *
            ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * (Real.sin ((env "e" + (env "f" * t))))⁻¹))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hs0 hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        have hdn0 : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn3c (by linear_combination (1) * h0)
        field_simp
        linear_combination (-env "a"*env "b"*env "c"*env "f"*Pk*Pm*S^2 -
            env "a"*env "b"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "a"*env "b"*env "d"*env "f"*Pk*Pm*S -
            env "b"^2*env "c"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "b"^2*env "c"*env "f"*Pk*Pm*S -
            env "b"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) -
            env "b"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "b"^2*env "d"*env "f"*Pk*Pm) * hP +
            (-2*env "a"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) - 2*env "a"*env "f"*Pk*Pm*S^2 -
            env "b"*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) - env "b"*env "f"*Pk*Pm*S^3 -
            env "b"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "b"*env "f"*Pk*Pm*S) * hr0 +
            (-2*env "c"*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) - env "c"*env "f"*Pk*Pm*S^3 +
            env "d"*env "f"*Pk*Pm*S^2) * hr1 +
            (env "a"*env "b"*env "d"*env "f"*Pk*Pm*S^3 - env "a"*env "b"*env "d"*env "f"*Pk*Pm*S +
            env "b"^2*env "d"*env "f"*Pk*Pm*S^2 - env "b"^2*env "d"*env "f"*Pk*Pm) * hr2c

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting
  _root_.OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.2.2 #1: closed form. -/
theorem rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.conditions
      rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.body
      rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, he2, he3, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  refine ⟨by tauto, ?_⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul_const _).congr_deriv ?_
  simp only [Pi.mul_apply]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (c + d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : c + d * cn = z4 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hb20 hb40
    grind
  · field_simp
    subst hw1 hz2 hz4
    clear hn1 hn2 hn3 hn4 hb20 hb40
    grind

theorem rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_real : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_off_all_cuts : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_complex : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm_holds_complex : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm, rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h3 := h (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm_holds_real : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm, rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h3 := h (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm_holds_real_integer_exponents : rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm, rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h3 := h (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedFormNondegenerate_holds_real_integer_exponents
