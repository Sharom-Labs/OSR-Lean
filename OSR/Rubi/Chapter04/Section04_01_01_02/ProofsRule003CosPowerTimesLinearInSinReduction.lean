module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.var "a") (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")))]
  independent := ["a", "b", "e", "f", "g", "p"]
  conditions := [.or (.int (.app2 .mul (.int 2) (.var "p"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18306
  description := "RUBI 4.1.1.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:3" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#3"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.conditions rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.body
    rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.result rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "g" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_2 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.body →
      (m < 0 → (env "g" * Real.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1,
        Toolkit.intValue_real_neg_one] at h hn1_0 hn1_1 hn1_2 ⊢
    tauto
  · simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m)) t :=
        by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.result) =
            fun w => ((((-1) * env "b") *
            ((env "g" * Real.cos ((env "e" + (env "f" * w))))) ^ (m + 1)) *
            (((env "f" * env "g") * (env "p" + 1)))⁻¹) + env "a" * Φ "I1" w := by
      funext w
      simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.body =
        ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m) *
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) := by
      simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "g" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (((-1) * env "b"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) ((hasDerivAt_const t (env "g")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t ((((env "f" * env "g") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn1_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_2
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
      linear_combination
    · have hdm : (env "g" * Real.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ m =
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Real.cos ((env "e" + (env "f" * t))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m + 1) =
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Real.cos ((env "e" + (env "f" * t))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m + 2) =
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Real.cos ((env "e" + (env "f" * t))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "g" * Real.cos ((env "e" + (env "f" * t))))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination

theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.conditions rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.body
    rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.result rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "g" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_2 : env "p" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.body →
      (m < 0 → (env "g" * Complex.cos ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1,
        Toolkit.intValue_complex_neg_one] at h hn1_0 hn1_1 hn1_2 ⊢
    tauto
  · simp only [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "g" *
        Complex.cos ((env "e" + (env "f" * t))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.result) =
            fun w => ((((-1) * env "b") *
            ((env "g" * Complex.cos ((env "e" + (env "f" * w))))) ^ (m + 1)) *
            (((env "f" * env "g") * (env "p" + 1)))⁻¹) + env "a" * Φ "I1" w := by
      funext w
      simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.body =
        ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m) *
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) := by
      simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "g" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((hasDerivAt_const t (((-1) * env "b"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) ((hasDerivAt_const t (env "g")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t ((((env "f" * env "g") * (env "p" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn1_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_2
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
      linear_combination
    · have hdm : (env "g" * Complex.cos ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ m =
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m + 1) =
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m + 2) =
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m - 1) *
          ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "g" * Complex.cos ((env "e" + (env "f" * t))))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.1.2 #3: rewriting as another integral. -/
theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.body
      rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.result rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  clear trig
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hn2 hn3 hb10
  grind

theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule003CosPowerTimesLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

end OSR.Rubi
