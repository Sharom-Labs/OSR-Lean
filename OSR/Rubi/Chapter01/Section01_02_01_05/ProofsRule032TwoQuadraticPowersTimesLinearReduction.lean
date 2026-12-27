module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules028To041WithPowersOfQuadratic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06 with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)]
  priority := 12166
  description := "RUBI 1.2.1.6 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:22" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#22"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.conditions rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn1 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn3 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emmm1, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn1 hn3 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m -
        1) * (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        (((((env "h" * env "p") * ((env "b" * env "d") + (((-1) * env "a") * env "e"))) +
        ((env "a" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((2 * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) +
        ((env "b" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * t)) +
        ((((env "h" * env "p") * ((env "c" * env "e") + (((-1) * env "b") * env "f"))) +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result) =
            fun w => (((env "h" * (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            ((-1) * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body =
        ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3
    have hn4_2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.conditions rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn1 : (env "e") ^ 2 + (((-4) * env "d") * env "f") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn3 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb2 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → ((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emmm1, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn1 hn3 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m -
        1) * (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) *
        (((((env "h" * env "p") * ((env "b" * env "d") + (((-1) * env "a") * env "e"))) +
        ((env "a" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) +
        (((((2 * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) +
        ((env "b" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * t)) +
        ((((env "h" * env "p") * ((env "c" * env "e") + (((-1) * env "b") * env "f"))) +
        ((env "c" * ((env "h" * env "e") + (((-2) * env "g") * env "f"))) *
        ((env "p" + env "q") + 1))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result) =
            fun w => (((env "h" * (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m)) *
            (((env "d" + (env "e" * w)) + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            ((-1) * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body =
        ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) *
        (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3
    have hn4_2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb2 (by omega)
      · subst hm0
        exact absurd hb2 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : ((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ k =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 1) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k + 2) =
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) *
            (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize (((env "d" + (env "e" * t)) + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #22: lowering the exponent of `a + b x + c x^2` and raising that of `d + e x + f x^2`. -/
theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.conditions
      rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body
      rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hf, hpq⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((Toolkit.hasDerivAt_pow_quadratic K hA.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul (-(2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + b * t + c * t ^ 2) p = U, P.pow (d + e * t + f * t ^ 2) q = W
  generalize hzA : a + b * t + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + e * t + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_off_all_cuts : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06_holds_complex_integer_exponents : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06_holds_complex : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06_holds_real : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06_holds_real_integer_exponents : rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      have h4 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule032TwoQuadraticPowersTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real_integer_exponents
