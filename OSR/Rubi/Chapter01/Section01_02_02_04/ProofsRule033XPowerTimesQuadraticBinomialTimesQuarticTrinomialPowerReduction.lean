module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules025To036OfXPowerTimesQuadraticBinomialTimesQuarticPower
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)]
  priority := 18327
  description := "RUBI 1.2.2.4 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:31" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#31"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.conditions rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hn2 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hn5_0 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn0 hn2 hn5_0 hn5_1 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        ((((env "b" * env "e") * ((env "m" + (2 * env "p")) + 1)) +
        ((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn2c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn5_1c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℝ) + ((k : ℤ) : ℝ) * 4 + 3 ≠ 0 :=
            fun h0 => hn2c (by linear_combination (1) * h0)
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.conditions rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hn2 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hn5_0 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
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
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn0 hn2 hn5_0 hn5_1 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        ((((env "b" * env "e") * ((env "m" + (2 * env "p")) + 1)) +
        ((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn2c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn5_1c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℂ) + ((k : ℤ) : ℂ) * 4 + 3 ≠ 0 :=
            fun h0 => hn2c (by linear_combination (1) * h0)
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

omit [CharZero 𝕜] in
/-- #31: lowering the exponent of `f x` by two. -/
theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.conditions
      rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body
      rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, -, hc, hn⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (-1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_trinomial a b c t))).const_mul
      (e * f * (c * (m + 4 * p + 3))⁻¹)).add (hΦ.const_mul (-(f ^ 2 * (c * (m + 4 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-1) hX0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_real : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_complex : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy_holds_complex_integer_exponents : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy_holds_complex : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy_holds_real : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy_holds_real_integer_exponents : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents
