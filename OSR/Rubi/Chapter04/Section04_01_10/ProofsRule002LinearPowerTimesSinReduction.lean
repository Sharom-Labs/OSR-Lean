module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["c", "d", "e", "f", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12740
  description := "RUBI 4.1.10 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:2" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.conditions rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate])
  have hn1_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "c" + (env "d" * w)) ≠ 0) := by
    intro w h
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one] at h hn1_0 hn1_1 ⊢
    tauto
  · simp only [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" + (env "d" * t))) ^ (m + 1) *
        Real.cos ((env "e" + (env "f" * t)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result) =
            fun w => ((((env "c" + (env "d" * w))) ^ (m + 1) *
            Real.sin ((env "e" + (env "f" * w)))) * ((env "d" * (env "m" + 1)))⁻¹) +
            (((-1) * env "f") * ((env "d" * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body =
        ((env "c" + (env "d" * t))) ^ (m) * Real.sin ((env "e" + (env "f" * t))) := by
      simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) → (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (hasDerivAt_const t (((env "d" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn1_1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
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
    · have hdm : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "c" + (env "d" * t))) ^ m = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "c" + (env "d" * t))) ^ (m + 1) = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "c" + (env "d" * t))) ^ (m + 2) = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "c" + (env "d" * t))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.conditions rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate])
  have hn1_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  have hn1_1 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc1
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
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
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body →
      (m < 0 → (env "c" + (env "d" * w)) ≠ 0) := by
    intro w h
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one] at h hn1_0 hn1_1 ⊢
    tauto
  · simp only [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "c" + (env "d" * t))) ^ (m + 1) *
        Complex.cos ((env "e" + (env "f" * t)))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result) =
            fun w => ((((env "c" + (env "d" * w))) ^ (m + 1) *
            Complex.sin ((env "e" + (env "f" * w)))) * ((env "d" * (env "m" + 1)))⁻¹) +
            (((-1) * env "f") * ((env "d" * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body =
        ((env "c" + (env "d" * t))) ^ (m) * Complex.sin ((env "e" + (env "f" * t))) := by
      simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) → (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdz (m +
        1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (hasDerivAt_const t (((env "d" * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn1_1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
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
    · have hdm : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "c" + (env "d" * t))) ^ m = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "c" + (env "d" * t))) ^ (m + 1) = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "c" + (env "d" * t))) ^ (m + 2) = ((env "c" + (env "d" * t))) ^ (m - 1) *
          ((env "c" + (env "d" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * t))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "c" + (env "d" * t))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.10 #2: raising `m` by 1. -/
theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.conditions
      rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.body rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.result
      rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + 1) = P.pow (c + d * t) m * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (c + d * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_real : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_complex : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy_holds_complex_integer_exponents : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy_holds_complex : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy_holds_real : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy_holds_real_integer_exponents : rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy, rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_10Rule002LinearPowerTimesSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule002LinearPowerTimesSinReductionListCopyNondegenerate_holds_real_integer_exponents
