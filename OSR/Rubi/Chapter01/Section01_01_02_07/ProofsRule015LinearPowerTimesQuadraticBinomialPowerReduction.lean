module

public import OSR.Calculus
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "p")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 0),
    .or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)]
  priority := 18325
  description := "RUBI 1.2.1.2 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:36" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#36"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
    rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "c" * (env "d") ^ 2) + (env "a" * (env "e") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hn3 : (env "m" + env "p") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate])
  have hn5_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + env "p") + 1 ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb1 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate])
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkk]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm2, emmk1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkk, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn3 hn5_0 hn5_1 ⊢
    tauto
  · simp only [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 2) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm2, emmk1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (k)) * ((env "e" * ((env "m" + env "p") + 1)))⁻¹) +
            ((((-1) * env "c") * env "p") * (((env "e") ^ 2 * ((env "m" + env "p") + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkk, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) * ((env "a" + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * ((env "m" + env "p") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3
    have hn5_1c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 2))) ^ k =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        linear_combination (-Pk*((k : ℤ) : ℝ)) * hr0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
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
        simp only [e0m, e1m, e2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 2))) ^ k =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        linear_combination (-env "d"*Pk*Pm*((k : ℤ) : ℝ) - env "e"*Pk*Pm*t*((k : ℤ) : ℝ)) * hr0

set_option maxHeartbeats 1000000 in
theorem rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
    rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "c" * (env "d") ^ 2) + (env "a" * (env "e") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hn3 : (env "m" + env "p") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate])
  have hn5_0 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + env "p") + 1 ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb1 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkk, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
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
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emm2, emmk1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkk, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn3 hn5_0 hn5_1 ⊢
    tauto
  · simp only [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 2) *
        ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emm2, emmk1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            ((env "a" + (env "c" * (w) ^ 2))) ^ (k)) * ((env "e" * ((env "m" + env "p") + 1)))⁻¹) +
            ((((-1) * env "c") * env "p") * (((env "e") ^ 2 * ((env "m" + env "p") + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkk, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) * ((env "a" + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * ((env "m" + env "p") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3
    have hn5_1c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 2))) ^ k =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : ((k : ℤ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
        rw [div_eq_iff hden]
        linear_combination (-Pk*((k : ℤ) : ℂ)) * hr0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb1 (by omega)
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
        simp only [e0m, e1m, e2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 2))) ^ k =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 2))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        linear_combination (-env "d"*Pk*Pm*((k : ℤ) : ℂ) - env "e"*Pk*Pm*t*((k : ℤ) : ℂ)) * hr0

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0))) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0))) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents
