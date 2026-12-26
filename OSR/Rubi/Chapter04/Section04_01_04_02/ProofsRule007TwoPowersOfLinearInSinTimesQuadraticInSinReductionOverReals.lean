module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.var "a") (.var "C"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.var "B") (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C")) (.app2 .add (.app2 .mul (.int 3) (.var "m")) (.app2 .mul (.int (-1)) (.var "n")))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)),
    .or (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 18652
  description := "RUBI 4.1.4.2 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):7" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#7"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.conditions rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body
    rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "b" * env "c") + (env "a" * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)) (by simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate])
  have hn4_1 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_3 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_4 : (2 * env "m") + 1 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn4_1 (by linear_combination (1) * hzb)
  have hdd : env "d" ≠ 0 := by
    intro hzd
    have hmono : env "b"*env "c" = 0 := by linear_combination (1) * hr0 - (env "a") * hzd
    simp [hn4_1, hn4_2] at hmono
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emm1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1,
        Toolkit.intValue_real_neg_one] at h hn4_1 hn4_2 hn4_3 hn4_4 hda hdd ⊢
    tauto
  · simp only [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((((env "A" *
        (((env "c") ^ 2 * (env "m" + 1)) + ((env "d") ^ 2 * (((2 * env "m") + env "n") + 2)))) +
        (((((-1) * env "B") * env "c") * env "d") * ((env "m" + ((-1) * env "n")) + (-1)))) +
        (((-1) * env "C") *
        (((env "c") ^ 2 * env "m") + (((-1) * (env "d") ^ 2) * (env "n" + 1))))) +
        ((env "d" *
        ((((env "A" * env "c") + (env "B" * env "d")) * ((env "m" + env "n") + 2)) +
        ((((-1) * env "c") * env "C") * ((3 * env "m") + ((-1) * env "n"))))) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emm1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.result) =
            fun w => (((((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
            (env "a" * env "C")) * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            (((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹) +
            ((-1) * (((((2 * env "b") * env "c") * env "d") * ((2 * env "m") + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_04_02Rule007TwoPowersOfLinearInSinTimesQuadraticInSinReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
        (env "a" *
        env "C")))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn4_4c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn4_4
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "d"^2 - env "B"*env "b"^2*env "d"^2 +
            env "C"*env "a"*env "b"*env "d"^2) * hP +
            (-env "A"*env "a"*env "c" - 2*env "A"*env "a"*env "d"*S - env "A"*env "b"*env "c"*S -
            2*env "A"*env "b"*env "d"*S^2 - env "A"*env "b"*env "d" - env "B"*env "a"*env "d" -
            2*env "B"*env "b"*env "d"*S - env "C"*env "a"*env "d"*S -
            2*env "C"*env "b"*env "d"*S^2) * hr0 +
            (env "A"*env "c"*env "d" + 2*env "A"*env "d"^2*S + env "B"*env "d"^2 +
            env "C"*env "d"^2*S) * hr1
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk -
            env "B"*env "b"^2*env "d"^3*Pk*S*((k : ℤ) : ℝ) - env "B"*env "b"^2*env "d"^3*Pk*S +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S) * hP +
            (-env "A"*env "a"*env "c"^2*Pk - env "A"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℝ) -
            3*env "A"*env "a"*env "c"*env "d"*Pk*S -
            env "A"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℝ) - 2*env "A"*env "a"*env "d"^2*Pk*S^2 -
            env "A"*env "b"*env "c"^2*Pk*S - env "A"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℝ) -
            3*env "A"*env "b"*env "c"*env "d"*Pk*S^2 - env "A"*env "b"*env "c"*env "d"*Pk -
            env "A"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℝ) - 2*env "A"*env "b"*env "d"^2*Pk*S^3 -
            env "A"*env "b"*env "d"^2*Pk*S - env "B"*env "a"*env "c"*env "d"*Pk*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "c"*env "d"*Pk - env "B"*env "a"*env "d"^2*Pk*S*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "d"^2*Pk*S - env "B"*env "b"*env "c"*env "d"*Pk*S*((k : ℤ) : ℝ) -
            2*env "B"*env "b"*env "c"*env "d"*Pk*S -
            env "B"*env "b"*env "d"^2*Pk*S^2*((k : ℤ) : ℝ) - 2*env "B"*env "b"*env "d"^2*Pk*S^2 -
            env "C"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℝ) -
            env "C"*env "a"*env "c"*env "d"*Pk*S - env "C"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℝ) -
            env "C"*env "a"*env "d"^2*Pk*S^2 -
            env "C"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℝ) -
            2*env "C"*env "b"*env "c"*env "d"*Pk*S^2 -
            env "C"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℝ) - 2*env "C"*env "b"*env "d"^2*Pk*S^3) *
            hr0 + (env "A"*env "c"^2*env "d"*Pk + env "A"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℝ) +
            3*env "A"*env "c"*env "d"^2*Pk*S + env "A"*env "d"^3*Pk*S^2*((k : ℤ) : ℝ) +
            2*env "A"*env "d"^3*Pk*S^2 + env "B"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "B"*env "c"*env "d"^2*Pk + env "B"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "B"*env "d"^3*Pk*S + env "C"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℝ) +
            env "C"*env "c"*env "d"^2*Pk*S + env "C"*env "d"^3*Pk*S^2*((k : ℤ) : ℝ) +
            env "C"*env "d"^3*Pk*S^2) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
            by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (env "A"*env "a"^2*env "d"^2*Pm +
            env "A"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S - env "B"*env "a"*env "b"*env "d"^2*Pm -
            env "B"*env "b"^2*env "c"*env "d"*Pm*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"^2*Pm*S*((m : ℤ) : ℝ) - env "B"*env "b"^2*env "d"^2*Pm*S +
            env "C"*env "a"^2*env "d"^2*Pm +
            env "C"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S) * hP +
            (-2*env "A"*env "a"*env "c"*Pm*S*((m : ℤ) : ℝ) - 2*env "A"*env "a"*env "c"*Pm*S -
            2*env "A"*env "a"*env "d"*Pm*S^2*((m : ℤ) : ℝ) - 4*env "A"*env "a"*env "d"*Pm*S^2 -
            2*env "A"*env "a"*env "d"*Pm*((m : ℤ) : ℝ) - env "A"*env "a"*env "d"*Pm -
            env "A"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℝ) - env "A"*env "b"*env "c"*Pm*S^2 -
            env "A"*env "b"*env "c"*Pm*((m : ℤ) : ℝ) - env "A"*env "b"*env "c"*Pm -
            env "A"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℝ) - 2*env "A"*env "b"*env "d"*Pm*S^3 -
            3*env "A"*env "b"*env "d"*Pm*S*((m : ℤ) : ℝ) - 3*env "A"*env "b"*env "d"*Pm*S -
            2*env "B"*env "a"*env "d"*Pm*S*((m : ℤ) : ℝ) - 3*env "B"*env "a"*env "d"*Pm*S -
            2*env "B"*env "b"*env "d"*Pm*S^2*((m : ℤ) : ℝ) - 2*env "B"*env "b"*env "d"*Pm*S^2 -
            env "B"*env "b"*env "d"*Pm + 2*env "C"*env "a"*env "c"*Pm*S*((m : ℤ) : ℝ) -
            3*env "C"*env "a"*env "d"*Pm*S^2 + env "C"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "b"*env "c"*Pm*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℝ) - 2*env "C"*env "b"*env "d"*Pm*S^3 +
            env "C"*env "b"*env "d"*Pm*S*((m : ℤ) : ℝ) - env "C"*env "b"*env "d"*Pm*S) * hr0 +
            (-env "A"*env "c"^2*Pm*((m : ℤ) : ℝ) - env "A"*env "c"^2*Pm +
            env "A"*env "c"*env "d"*Pm*S*((m : ℤ) : ℝ) - env "A"*env "c"*env "d"*Pm*S +
            2*env "A"*env "d"^2*Pm*S^2*((m : ℤ) : ℝ) + 2*env "A"*env "d"^2*Pm*S^2 +
            env "B"*env "c"*env "d"*Pm*((m : ℤ) : ℝ) - env "B"*env "c"*env "d"*Pm +
            env "B"*env "d"^2*Pm*S*((m : ℤ) : ℝ) + env "B"*env "d"^2*Pm*S +
            env "C"*env "c"^2*Pm*((m : ℤ) : ℝ) + env "C"*env "c"*env "d"*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "c"*env "d"*Pm*S + env "C"*env "d"^2*Pm*S^2) * hr1
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        have hdn0 : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        field_simp
        linear_combination (env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2 -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            2*env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2 +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2) * hP +
            (-2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            4*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            6*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) -
            4*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2 -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) -
            3*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℝ) -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℝ) -
            2*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2 -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            3*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            3*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3 -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S +
            2*env "C"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            3*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            3*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℝ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℝ) -
            2*env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2) * hr0 +
            (-env "A"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "A"*env "c"^3*env "f"*Pk*Pm -
            env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            2*env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            3*env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2 +
            env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3 -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm +
            2*env "B"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2 + env "C"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            env "C"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3) * hr1

end

end OSR.Rubi
