module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.var "p")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.var "p") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "e", "f", "A", "B", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12887
  description := "RUBI 4.1.7 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:5" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#5"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.conditions rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.body
    rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.result rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : env "a" + env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.var "a") (.var "b")) (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate])
  have hn2_1 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_4 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have em1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1 hn2_1 hn2_2 hn2_4 ⊢
    tauto
  · simp only [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m + 1) *
        (((env "a" * env "B") +
        (((-1) * env "A") * (((2 * env "a") * (env "p" + 1)) + (env "b" * ((2 * env "p") + 3))))) +
        (((2 * ((env "A" * env "b") + (((-1) * env "a") * env "B"))) * (env "p" + 2)) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.result) =
            fun w => ((((((-1) * ((env "A" * env "b") + (((-1) * env "a") * env "B"))) *
            Real.cos ((env "e" + (env "f" * w)))) * Real.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))) ^ 2))) ^ (m + 1)) *
            (((((2 * env "a") * env "f") * (env "a" + env "b")) * (env "p" + 1)))⁻¹) +
            ((-1) * ((((2 * env "a") * (env "a" + env "b")) * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.body =
        ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m) *
        (env "A" + (env "B" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        ((env "A" * env "b") +
        (((-1) * env "a") *
        env "B"))))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).pow 2))))).mul (hasDerivAt_const t ((((((2 * env "a") * env "f") * (env "a" + env "b")) * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_4c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_4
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
      linear_combination (-env "A"*env "a"*env "b" - 3*env "A"*env "b"^2*S^2 + env "B"*env "a"^2 +
          3*env "B"*env "a"*env "b"*S^2) * hP
    · have hdm : (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) ≠ 0 ∨ 0 ≤ m -
        1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ m =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m + 1) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m + 2) =
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m - 1) *
          ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^2*env "b"*env "f"*P -
          2*env "A"*env "a"*env "b"^2*env "f"*P*S^2*((m : ℤ) : ℝ) -
          4*env "A"*env "a"*env "b"^2*env "f"*P*S^2 -
          2*env "A"*env "b"^3*env "f"*P*S^4*((m : ℤ) : ℝ) - 3*env "A"*env "b"^3*env "f"*P*S^4 +
          env "B"*env "a"^3*env "f"*P + 2*env "B"*env "a"^2*env "b"*env "f"*P*S^2*((m : ℤ) : ℝ) +
          4*env "B"*env "a"^2*env "b"*env "f"*P*S^2 +
          2*env "B"*env "a"*env "b"^2*env "f"*P*S^4*((m : ℤ) : ℝ) +
          3*env "B"*env "a"*env "b"^2*env "f"*P*S^4) * hP

theorem rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.conditions rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.body
    rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.result rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : env "a" + env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.var "a") (.var "b")) (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate])
  have hn2_1 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_2 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_4 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have em1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * w)))) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1 hn2_1 hn2_2 hn2_4 ⊢
    tauto
  · simp only [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m + 1) *
        (((env "a" * env "B") +
        (((-1) * env "A") * (((2 * env "a") * (env "p" + 1)) + (env "b" * ((2 * env "p") + 3))))) +
        (((2 * ((env "A" * env "b") + (((-1) * env "a") * env "B"))) * (env "p" + 2)) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.result) =
            fun w => ((((((-1) * ((env "A" * env "b") + (((-1) * env "a") * env "B"))) *
            Complex.cos ((env "e" + (env "f" * w)))) * Complex.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * w)))) ^ 2))) ^ (m + 1)) *
            (((((2 * env "a") * env "f") * (env "a" + env "b")) * (env "p" + 1)))⁻¹) +
            ((-1) * ((((2 * env "a") * (env "a" + env "b")) * (env "p" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.body =
        ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m) *
        (env "A" + (env "B" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        ((env "A" * env "b") +
        (((-1) * env "a") *
        env "B"))))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).pow 2))))).mul (hasDerivAt_const t ((((((2 * env "a") * env "f") * (env "a" + env "b")) * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      add_sub_cancel_right]
    have hn2_4c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_4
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
      linear_combination (-env "A"*env "a"*env "b" - 3*env "A"*env "b"^2*S^2 + env "B"*env "a"^2 +
          3*env "B"*env "a"*env "b"*S^2) * hP
    · have hdm : (env "a" +
        (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ m =
          ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m - 1) *
          ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m + 1) =
          ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m - 1) *
          ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m + 2) =
          ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m - 1) *
          ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) ^ (m -
          1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "A"*env "a"^2*env "b"*env "f"*P -
          2*env "A"*env "a"*env "b"^2*env "f"*P*S^2*((m : ℤ) : ℂ) -
          4*env "A"*env "a"*env "b"^2*env "f"*P*S^2 -
          2*env "A"*env "b"^3*env "f"*P*S^4*((m : ℤ) : ℂ) - 3*env "A"*env "b"^3*env "f"*P*S^4 +
          env "B"*env "a"^3*env "f"*P + 2*env "B"*env "a"^2*env "b"*env "f"*P*S^2*((m : ℤ) : ℂ) +
          4*env "B"*env "a"^2*env "b"*env "f"*P*S^2 +
          2*env "B"*env "a"*env "b"^2*env "f"*P*S^4*((m : ℤ) : ℂ) +
          3*env "B"*env "a"*env "b"^2*env "f"*P*S^4) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.7 #5: raising `p` by 1. -/
theorem rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.conditions
      rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.body rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.result
      rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * (I.sin (e + f * x)) ^ 2) (p + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * (I.sin (e + f * v)) ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_pow 2).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = P.pow
    (a + b * (I.sin (e + f * t)) ^ 2) p * (a + b * (I.sin (e + f * t)) ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t)) ^ 2) p = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 ^ 2 = z1 at *
  generalize hw1 : a + b = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_real : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_complex : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy, rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.var "a") (.var "b")) (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy_holds_complex : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy, rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.var "a") (.var "b")) (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy_holds_real : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy, rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.var "a") (.var "b")) (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy_holds_real_integer_exponents : rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "f")) (.app2 .add (.var "a") (.var "b"))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy, rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h1 := h (.ne (.app2 .add (.var "a") (.var "b")) (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_07Rule005PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinReductionListCopyNondegenerate_holds_real_integer_exponents
