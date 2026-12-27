module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules032To047WithPowersOfCosAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.app2 .add (.var "m") (.int 3)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.var "m") (.int 4)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ge (.var "m") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 3))) (.int 0)]
  priority := 17816
  description := "RUBI 4.1.2.2 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:26" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#26"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.body
    rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.result rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 3))) (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  have hn3_2 : env "m" + 3 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb2 : m < 0 := by
    have h := hc (.gt (.int 0) (.var "m")) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (0 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em2, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * env "d") * (env "m" + 2)) + ((((-1) * env "a") * env "c") * (env "m" + 3))) +
        ((((env "b" * env "c") * (env "m" + 3)) + ((((-1) * env "a") * env "d") * (env "m" + 4))) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.result) =
            fun w => (((env "d" * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 2)) *
            ((((env "b") ^ 2 * env "f") * (env "m" + 3)))⁻¹) +
            ((-1) * (((env "b") ^ 2 * (env "m" + 3)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em2, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.body =
        ((Real.cos ((env "e" + (env "f" * t)))) ^ 2 *
        ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m)) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 2) _ (hdz (m + 2) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "b") ^ 2 * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m + 2 - 1 = m + 1 by ring]
    have hn3_2c : ((m : ℤ) : ℝ) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (2*env "a"*env "b"*env "d" - 3*env "b"^2*env "c" - env "b"^2*env "d"*S) *
          hP + (3*env "c" + 3*env "d"*S) * hr0
    · have hdm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1, e2]
      generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "a"^2*env "b"*env "d"*env "f"*P*((m : ℤ) : ℝ) +
          2*env "a"^2*env "b"*env "d"*env "f"*P -
          env "a"*env "b"^2*env "c"*env "f"*P*((m : ℤ) : ℝ) -
          3*env "a"*env "b"^2*env "c"*env "f"*P +
          env "a"*env "b"^2*env "d"*env "f"*P*S*((m : ℤ) : ℝ) +
          env "a"*env "b"^2*env "d"*env "f"*P*S - env "b"^3*env "c"*env "f"*P*S*((m : ℤ) : ℝ) -
          3*env "b"^3*env "c"*env "f"*P*S - env "b"^3*env "d"*env "f"*P*S^2) * hP +
          (env "a"*env "c"*env "f"*P*((m : ℤ) : ℝ) + 3*env "a"*env "c"*env "f"*P +
          env "a"*env "d"*env "f"*P*S*((m : ℤ) : ℝ) + 3*env "a"*env "d"*env "f"*P*S +
          env "b"*env "c"*env "f"*P*S*((m : ℤ) : ℝ) + 3*env "b"*env "c"*env "f"*P*S +
          env "b"*env "d"*env "f"*P*S^2*((m : ℤ) : ℝ) + 3*env "b"*env "d"*env "f"*P*S^2) * hr0

theorem rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.conditions rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.body
    rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.result rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 3))) (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate])
  have hn3_0 : env "b" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  have hn3_2 : env "m" + 3 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb2 : m < 0 := by
    have h := hc (.gt (.int 0) (.var "m")) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (0 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em2, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * env "d") * (env "m" + 2)) + ((((-1) * env "a") * env "c") * (env "m" + 3))) +
        ((((env "b" * env "c") * (env "m" + 3)) + ((((-1) * env "a") * env "d") * (env "m" + 4))) *
        Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.result) =
            fun w => (((env "d" * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 2)) *
            ((((env "b") ^ 2 * env "f") * (env "m" + 3)))⁻¹) +
            ((-1) * (((env "b") ^ 2 * (env "m" + 3)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em2, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.body =
        ((Complex.cos ((env "e" + (env "f" * t)))) ^ 2 *
        ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m)) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 2) _ (hdz (m + 2) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "b") ^ 2 * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m + 2 - 1 = m + 1 by ring]
    have hn3_2c : ((m : ℤ) : ℂ) + 3 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (2*env "a"*env "b"*env "d" - 3*env "b"^2*env "c" - env "b"^2*env "d"*S) *
          hP + (3*env "c" + 3*env "d"*S) * hr0
    · have hdm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
        by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1, e2]
      generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (env "a"^2*env "b"*env "d"*env "f"*P*((m : ℤ) : ℂ) +
          2*env "a"^2*env "b"*env "d"*env "f"*P -
          env "a"*env "b"^2*env "c"*env "f"*P*((m : ℤ) : ℂ) -
          3*env "a"*env "b"^2*env "c"*env "f"*P +
          env "a"*env "b"^2*env "d"*env "f"*P*S*((m : ℤ) : ℂ) +
          env "a"*env "b"^2*env "d"*env "f"*P*S - env "b"^3*env "c"*env "f"*P*S*((m : ℤ) : ℂ) -
          3*env "b"^3*env "c"*env "f"*P*S - env "b"^3*env "d"*env "f"*P*S^2) * hP +
          (env "a"*env "c"*env "f"*P*((m : ℤ) : ℂ) + 3*env "a"*env "c"*env "f"*P +
          env "a"*env "d"*env "f"*P*S*((m : ℤ) : ℂ) + 3*env "a"*env "d"*env "f"*P*S +
          env "b"*env "c"*env "f"*P*S*((m : ℤ) : ℂ) + 3*env "b"*env "c"*env "f"*P*S +
          env "b"*env "d"*env "f"*P*S^2*((m : ℤ) : ℂ) + 3*env "b"*env "d"*env "f"*P*S^2) * hr0

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewriting
  _root_.OSR.Rubi.rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule006CosPowerTimesSinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule025CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule039CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule081CosPowerTimesSinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule016CosPowerTimesTwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_02Rule023CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitution
  _root_.OSR.Rubi.rubi04_01_02_02Rule069CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule070CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule079CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule080CosPowerTimesSinPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_02Rule068CosPowerTimesSinPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #26: raising `m` by 1. -/
theorem rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.conditions
      rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.body
      rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.result rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, -, -, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1q.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_two _ hb10, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : m + 3 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind

theorem rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_real : rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_complex : rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 3))) (.int 0))]
    (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy, rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h1 := h (.ge (.var "m") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h2 := h (.gt (.int 0) (.var "m")) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy_holds_complex : rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 3))) (.int 0))]
    (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy, rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h1 := h (.ge (.var "m") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h2 := h (.gt (.int 0) (.var "m")) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy_holds_real : rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 3))) (.int 0))]
    (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy, rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h1 := h (.ge (.var "m") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h2 := h (.gt (.int 0) (.var "m")) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 3))) (.int 0))]
    (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy, rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h1 := h (.ge (.var "m") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h2 := h (.gt (.int 0) (.var "m")) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_02Rule026CosSquaredTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents
