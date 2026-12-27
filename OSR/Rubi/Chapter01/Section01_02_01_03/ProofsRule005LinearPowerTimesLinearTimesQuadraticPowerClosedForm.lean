module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PolynomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "g")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)]
  priority := 3440
  description := "RUBI 1.2.1.3 #5"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#5"

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body
    rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hr2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "e" * env "f") + (((-1) * env "d") * env "g") ≠ 0 := by
    have h := hc3
    simp [Condition.Holds, Defined, eval] at h
    intro h0; apply h.2; linear_combination h0
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "c") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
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
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn3_0 hn3_1 hn3_2 hda hdc ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w)
        rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result) =
            fun w => ((((((-1) * env "f") * env "g") * ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "b" * (env "p" + 1)) *
            ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹) := by
      funext w
      simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((((-1) * env "f") *
        env "g"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "b" * (env "p" + 1)) * ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℝ) + (2 * ((k : ℤ) : ℝ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr1
    have hn3_1c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (0) * hr0 +
            (-env "a"*env "e"*env "f"*env "g"/3 + env "b"*env "d"*env "g"^2*t/3 -
            env "b"*env "e"*env "f"^2/3 - env "b"*env "e"*env "f"*env "g"*t -
            2*env "c"*env "d"*env "f"*env "g"*t/3 - env "c"*env "e"*env "f"*env "g"*t^2) * hr1c +
            (0) * hr2
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "e"*env "f"^2*Pk/2 +
            env "b"*env "d"*env "f"*env "g"*Pk*t*((k : ℤ) : ℝ)/2 +
            3*env "b"*env "d"*env "f"*env "g"*Pk*t/4 + env "b"*env "e"*env "f"^2*Pk*t/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2*((k : ℤ) : ℝ)/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2) * hr0 +
            (env "a"*env "b"^2*env "d"*env "g"^2*Pk*t/2 -
            env "a"*env "b"^2*env "e"*env "f"^2*Pk/2 -
            env "a"*env "b"^2*env "e"*env "f"*env "g"*Pk*t -
            env "b"^3*env "d"*env "f"*env "g"*Pk*t/4 + env "b"^3*env "d"*env "g"^2*Pk*t^2/2 -
            env "b"^3*env "e"*env "f"^2*Pk*t/2 - 5*env "b"^3*env "e"*env "f"*env "g"*Pk*t^2/4 -
            env "b"^2*env "c"*env "d"*env "f"*env "g"*Pk*t^2 +
            env "b"^2*env "c"*env "d"*env "g"^2*Pk*t^3/2 -
            env "b"^2*env "c"*env "e"*env "f"^2*Pk*t^2/2 -
            2*env "b"^2*env "c"*env "e"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "d"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "e"*env "f"*env "g"*Pk*t^4) * hr1c +
            (env "a"^2*env "e"*env "f"*Pk + env "a"*env "b"*env "d"*env "g"*Pk*t/2 +
            env "a"*env "b"*env "e"*env "f"*Pk*t + env "b"^2*env "d"*env "g"*Pk*t^2/2 +
            env "b"^2*env "e"*env "f"*Pk*t^2/4 + env "b"*env "c"*env "d"*env "g"*Pk*t^3/2) * hr2
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (-env "d"*env "e"*env "f"^2*Pm - env "e"^2*env "f"^2*Pm*t) * hr0 +
            (-env "a"*env "b"*env "d"*env "e"*env "f"*env "g"*Pm -
            env "a"*env "b"*env "e"^2*env "f"*env "g"*Pm*t -
            env "b"^2*env "d"*env "e"*env "f"*env "g"*Pm*t -
            env "b"^2*env "e"^2*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "d"*env "e"*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "e"^2*env "f"*env "g"*Pm*t^3) * hr1c +
            (-2*env "a"*env "d"*env "e"*env "f"*Pm - 2*env "a"*env "e"^2*env "f"*Pm*t -
            env "b"*env "d"^2*env "g"*Pm*t - env "b"*env "d"*env "e"*env "g"*Pm*t^2) * hr2
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "e" * env "f" + -(env "d" * env "g") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        field_simp
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "d"*env "e"*env "f"^2*Pk*Pm*((m : ℤ) : ℝ)/2 +
            env "a"*env "d"*env "e"*env "f"^2*Pk*Pm/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((k : ℤ) : ℝ)/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/4 +
            3*env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℝ) +
            3*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/4 +
            7*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/4 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((k : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "g"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"^2*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t +
            env "a"*env "b"^2*env "d"*env "e"*env "g"^2*Pk*Pm*t^2/2 -
            env "a"*env "b"^2*env "e"^2*env "f"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^2 -
            env "b"^3*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"^3*env "d"^2*env "g"^2*Pk*Pm*t^2/2 -
            env "b"^3*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 -
            3*env "b"^3*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/2 +
            env "b"^3*env "d"*env "e"*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^3*env "e"^2*env "f"^2*Pk*Pm*t^2/2 -
            5*env "b"^3*env "e"^2*env "f"*env "g"*Pk*Pm*t^3/4 -
            env "b"^2*env "c"*env "d"^2*env "f"*env "g"*Pk*Pm*t^2 +
            env "b"^2*env "c"*env "d"^2*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^2*env "c"*env "d"*env "e"*env "f"^2*Pk*Pm*t^2/2 -
            3*env "b"^2*env "c"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^3 +
            env "b"^2*env "c"*env "d"*env "e"*env "g"^2*Pk*Pm*t^4/2 -
            env "b"^2*env "c"*env "e"^2*env "f"^2*Pk*Pm*t^3/2 -
            2*env "b"^2*env "c"*env "e"^2*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "d"^2*env "f"*env "g"*Pk*Pm*t^3 -
            2*env "b"*env "c"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^5) * hr1c +
            (env "a"^2*env "d"*env "e"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "a"^2*env "d"*env "e"*env "f"*Pk*Pm +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℝ)/2 +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t*((m : ℤ) : ℝ) +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2/2 +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ) +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℝ)/2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2/2 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2*((m : ℤ) : ℝ)/4 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2/4 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3/2 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3*((m : ℤ) : ℝ)/4 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3/4 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℝ)/2 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4*((m : ℤ) : ℝ)/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4/2) * hr2

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body
    rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result
  intro env hc t hF
  have hr0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hr1 : (env "m" + (2 * env "p")) + 3 - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hr2 : ((2 * env "c") * env "f") + (((-1) * env "b") * env "g") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)) (by simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "e" * env "f") + (((-1) * env "d") * env "g") ≠ 0 := by
    have h := hc3
    simp [Condition.Holds, Defined, eval] at h
    intro h0; apply h.2; linear_combination h0
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "c") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  have hdc : env "c" ≠ 0 := by
    intro hzc
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (1) * hr0 - (-4*env "a") * hzc
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn3_0 (by linear_combination (1) * hzb)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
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
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn3_0 hn3_1 hn3_2 hda hdc ⊢
    tauto
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result) =
            fun w => ((((((-1) * env "f") * env "g") * ((env "d" + (env "e" * w))) ^ (m + 1)) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k + 1)) *
            (((env "b" * (env "p" + 1)) *
            ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹) := by
      funext w
      simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body =
        (((env "d" + (env "e" * t))) ^ (m) * (env "f" + (env "g" * t))) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((hasDerivAt_const t ((((-1) * env "f") *
        env "g"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((env "b" * (env "p" + 1)) * ((env "e" * env "f") + (((-1) * env "d") * env "g"))))⁻¹))).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hr1c : (((m : ℤ) : ℂ) + (2 * ((k : ℤ) : ℂ))) + 3 - (0) = 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hr1
    have hn3_1c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (0) * hr0 +
            (-env "a"*env "e"*env "f"*env "g"/3 + env "b"*env "d"*env "g"^2*t/3 -
            env "b"*env "e"*env "f"^2/3 - env "b"*env "e"*env "f"*env "g"*t -
            2*env "c"*env "d"*env "f"*env "g"*t/3 - env "c"*env "e"*env "f"*env "g"*t^2) * hr1c +
            (0) * hr2
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "e"*env "f"^2*Pk/2 +
            env "b"*env "d"*env "f"*env "g"*Pk*t*((k : ℤ) : ℂ)/2 +
            3*env "b"*env "d"*env "f"*env "g"*Pk*t/4 + env "b"*env "e"*env "f"^2*Pk*t/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2*((k : ℤ) : ℂ)/2 +
            env "b"*env "e"*env "f"*env "g"*Pk*t^2) * hr0 +
            (env "a"*env "b"^2*env "d"*env "g"^2*Pk*t/2 -
            env "a"*env "b"^2*env "e"*env "f"^2*Pk/2 -
            env "a"*env "b"^2*env "e"*env "f"*env "g"*Pk*t -
            env "b"^3*env "d"*env "f"*env "g"*Pk*t/4 + env "b"^3*env "d"*env "g"^2*Pk*t^2/2 -
            env "b"^3*env "e"*env "f"^2*Pk*t/2 - 5*env "b"^3*env "e"*env "f"*env "g"*Pk*t^2/4 -
            env "b"^2*env "c"*env "d"*env "f"*env "g"*Pk*t^2 +
            env "b"^2*env "c"*env "d"*env "g"^2*Pk*t^3/2 -
            env "b"^2*env "c"*env "e"*env "f"^2*Pk*t^2/2 -
            2*env "b"^2*env "c"*env "e"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "d"*env "f"*env "g"*Pk*t^3 -
            env "b"*env "c"^2*env "e"*env "f"*env "g"*Pk*t^4) * hr1c +
            (env "a"^2*env "e"*env "f"*Pk + env "a"*env "b"*env "d"*env "g"*Pk*t/2 +
            env "a"*env "b"*env "e"*env "f"*Pk*t + env "b"^2*env "d"*env "g"*Pk*t^2/2 +
            env "b"^2*env "e"*env "f"*Pk*t^2/4 + env "b"*env "c"*env "d"*env "g"*Pk*t^3/2) * hr2
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        field_simp
        have hden : env "f" * env "e" + -(env "g" * env "d") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (-env "d"*env "e"*env "f"^2*Pm - env "e"^2*env "f"^2*Pm*t) * hr0 +
            (-env "a"*env "b"*env "d"*env "e"*env "f"*env "g"*Pm -
            env "a"*env "b"*env "e"^2*env "f"*env "g"*Pm*t -
            env "b"^2*env "d"*env "e"*env "f"*env "g"*Pm*t -
            env "b"^2*env "e"^2*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "d"*env "e"*env "f"*env "g"*Pm*t^2 -
            env "b"*env "c"*env "e"^2*env "f"*env "g"*Pm*t^3) * hr1c +
            (-2*env "a"*env "d"*env "e"*env "f"*Pm - 2*env "a"*env "e"^2*env "f"*Pm*t -
            env "b"*env "d"^2*env "g"*Pm*t - env "b"*env "d"*env "e"*env "g"*Pm*t^2) * hr2
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        have hdn0 : env "e" * env "f" + -(env "d" * env "g") ≠ 0 :=
            fun h0 => hn3_2 (by linear_combination (1) * h0)
        field_simp
        refine mul_left_cancel₀ hn3_0 ?_
        linear_combination (env "a"*env "d"*env "e"*env "f"^2*Pk*Pm*((m : ℤ) : ℂ)/2 +
            env "a"*env "d"*env "e"*env "f"^2*Pk*Pm/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "e"^2*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((k : ℤ) : ℂ)/2 +
            env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/4 +
            3*env "b"*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "b"*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 +
            env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((k : ℤ) : ℂ) +
            3*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/4 +
            7*env "b"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/4 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"^2*Pk*Pm*t^2/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((k : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"*env "e"^2*env "f"*env "g"*Pk*Pm*t^3) * hr0 +
            (env "a"*env "b"^2*env "d"^2*env "g"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"^2*Pk*Pm/2 -
            env "a"*env "b"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t +
            env "a"*env "b"^2*env "d"*env "e"*env "g"^2*Pk*Pm*t^2/2 -
            env "a"*env "b"^2*env "e"^2*env "f"^2*Pk*Pm*t/2 -
            env "a"*env "b"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^2 -
            env "b"^3*env "d"^2*env "f"*env "g"*Pk*Pm*t/4 +
            env "b"^3*env "d"^2*env "g"^2*Pk*Pm*t^2/2 -
            env "b"^3*env "d"*env "e"*env "f"^2*Pk*Pm*t/2 -
            3*env "b"^3*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^2/2 +
            env "b"^3*env "d"*env "e"*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^3*env "e"^2*env "f"^2*Pk*Pm*t^2/2 -
            5*env "b"^3*env "e"^2*env "f"*env "g"*Pk*Pm*t^3/4 -
            env "b"^2*env "c"*env "d"^2*env "f"*env "g"*Pk*Pm*t^2 +
            env "b"^2*env "c"*env "d"^2*env "g"^2*Pk*Pm*t^3/2 -
            env "b"^2*env "c"*env "d"*env "e"*env "f"^2*Pk*Pm*t^2/2 -
            3*env "b"^2*env "c"*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^3 +
            env "b"^2*env "c"*env "d"*env "e"*env "g"^2*Pk*Pm*t^4/2 -
            env "b"^2*env "c"*env "e"^2*env "f"^2*Pk*Pm*t^3/2 -
            2*env "b"^2*env "c"*env "e"^2*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "d"^2*env "f"*env "g"*Pk*Pm*t^3 -
            2*env "b"*env "c"^2*env "d"*env "e"*env "f"*env "g"*Pk*Pm*t^4 -
            env "b"*env "c"^2*env "e"^2*env "f"*env "g"*Pk*Pm*t^5) * hr1c +
            (env "a"^2*env "d"*env "e"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "a"^2*env "d"*env "e"*env "f"*Pk*Pm +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            env "a"^2*env "e"^2*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t*((m : ℤ) : ℂ)/2 +
            env "a"*env "b"*env "d"^2*env "g"*Pk*Pm*t/2 +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t*((m : ℤ) : ℂ) +
            env "a"*env "b"*env "d"*env "e"*env "f"*Pk*Pm*t +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "a"*env "b"*env "d"*env "e"*env "g"*Pk*Pm*t^2/2 +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ) +
            env "a"*env "b"*env "e"^2*env "f"*Pk*Pm*t^2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2*((m : ℤ) : ℂ)/2 +
            env "b"^2*env "d"^2*env "g"*Pk*Pm*t^2/2 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2*((m : ℤ) : ℂ)/4 +
            env "b"^2*env "d"*env "e"*env "f"*Pk*Pm*t^2/4 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"^2*env "d"*env "e"*env "g"*Pk*Pm*t^3/2 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3*((m : ℤ) : ℂ)/4 +
            env "b"^2*env "e"^2*env "f"*Pk*Pm*t^3/4 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3*((m : ℤ) : ℂ)/2 +
            env "b"*env "c"*env "d"^2*env "g"*Pk*Pm*t^3/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4*((m : ℤ) : ℂ)/2 +
            env "b"*env "c"*env "d"*env "e"*env "g"*Pk*Pm*t^4/2) * hr2

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body
      rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  obtain ⟨hq, hm, hf, hn⟩ := hcs
  obtain ⟨hL, hQ⟩ := hF
  let D := b * (p + 1) * (e * f + -(d * g))
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hn.1.1 hn.1.2) hn.2
  refine ⟨⟨⟨hL.mono fun _ h => K.defined_add_one h, hQ.mono fun _ h => K.defined_add_one h⟩,
    Or.inl hn⟩, ?_⟩
  have h1 := K.hasDerivAt_comp (f := fun v => d + e * v) (K.defined_add_one hL.self_of_nhds)
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have h2 := K.hasDerivAt_comp (f := fun v => a + b * v + c * v ^ 2)
    (K.defined_add_one hQ.self_of_nhds) (Toolkit.hasDerivAt_quadratic_trinomial a b c t)
  rw [K.pow_neg_one]
  convert ((h1.const_mul (-(f * g))).mul h2).mul_const D⁻¹ using 1
  · funext v
    simp only [Pi.mul_apply]
    ring
  simp only [add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hL.self_of_nhds),
    K.pow_add_one _ (K.ne_zero _ _ hQ.self_of_nhds)]
  apply Eq.symm; apply (mul_inv_eq_iff_eq_mul₀ hD).2
  generalize P.pow (d + e * t) m = X, P.pow (a + b * t + c * t ^ 2) p = Y
  dsimp [D]
  have hm' : m + 1 = -2 * (p + 1) := by linear_combination hm
  rw [hm']
  have hc : c ≠ 0 := by
    intro h
    have hb2 : b ^ 2 = 0 := by simpa [h] using hq
    exact (pow_ne_zero 2 hn.1.1) hb2
  have hbf : b * f - 2 * a * g = 0 := by
    apply (mul_eq_zero.mp (show 2 * c * (b * f - 2 * a * g) = 0 by
      linear_combination g * hq + b * hf)).resolve_left (mul_ne_zero two_ne_zero hc)
  linear_combination X * Y * (p + 1) *
    (-(e * f) * hbf + -(d * g * t) * hf)

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open Calculus

/-- RUBI 1.2.1.3, Toolkit.Statements.Helpers.integrationRecovered_source rule 5 (OSR legacy ID). -/
def rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormSourceCopy : CalculusRule := { rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm with
  id := "integration.rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedFormSourceCopy"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:5"
  priority := 101288
  description := "RUBI 1.2.1.3, source rule 5 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:5"
    "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#5" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := rubi01_02_01_03Rule005LinearPowerTimesLinearTimesQuadraticPowerClosedForm.conditions ++
    [.ne (.var "e") (.int 0), .ne (.var "m") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)] }

end

end OSR.Rubi
