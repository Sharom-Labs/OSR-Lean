module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_13.StatedRules001To024
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cosh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9804
  description := "RUBI 6.1.13 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n:14" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.13 (d+e x)^m sinh(a+b x+c x^2)^n.m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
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
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, emmm1, emmm2, Toolkit.intValue_real_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.real, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Real.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.real, emmm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Real.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) * ((2 * env "c"))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) * ((2 * env "c"))⁻¹) *
            Φ "I1" w + ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) *
            Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Real.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Real.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Real.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
      have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
      have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
      have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
      have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
      have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
      have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
      field_simp
      ring

set_option maxHeartbeats 1000000 in
theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hn1 : (env "b" * env "e") + (((-2) * env "c") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hc2 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
  have hn2_1 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate])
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
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) := by
    intro w h
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, emmm1, emmm2, Toolkit.intValue_complex_two] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1 hn2_1 ⊢
    try tauto
  · simp only [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hΦ'1 : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m - 1) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.1 using 1
      simp [eval, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ'2 : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t))) ^ (m - 2) *
        Complex.sinh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)))) t := by
      convert hΦ.2 using 1
      simp [eval, FieldInterpretation.complex, emmm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result) =
            fun w => (((env "e" * ((env "d" + (env "e" * w))) ^ (m - 1)) *
            Complex.sinh (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)))) *
            ((2 * env "c"))⁻¹) +
            (((-1) * ((env "b" * env "e") + (((-2) * env "c") * env "d"))) * ((2 * env "c"))⁻¹) *
            Φ "I1" w + ((((-1) * (env "e") ^ 2) * (env "m" + (-1))) * ((2 * env "c"))⁻¹) *
            Φ "I2" w := by
      funext w
      simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        Complex.cosh (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) := by
      simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (env "e")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_sinh _).comp t (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((2 * env "c"))⁻¹))).add (hΦ'1.const_mul _)).add (hΦ'2.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply,
      show m - 1 - 1 = m -
          2 by ring]
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.cosh_sq_sub_sinh_sq ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd hb0 (by omega)
    · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "d" + (env "e" * t))) ^ (m - 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "d" + (env "e" * t))) ^ (m) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 2) *
          ((env "d" + (env "e" * t))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "e" * t))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "d" + (env "e" * t))) ^ (m - 2) = Pm
      generalize Complex.sinh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = S at hP ⊢
      generalize Complex.cosh ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) = C at hP ⊢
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

/-- 6.1.13 #14: splitting into two integrals. -/
theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.conditions
      rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.body rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.result
      rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (a + b * x + c * x ^ 2) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (d + e * t) (m + (-2)) = P.pow (d + e * t) m / (d + e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 h2 hp1 hp2
  have hsc0 := fc.hsq (a + b * t + c * t ^ 2)
  generalize I.fn UnaryOperation.sinh (a + b * t + c * t ^ 2) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a + b * t + c * t ^ 2) = ch1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W1 at *
  generalize P.pow (d + e * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hw1 : b * e + -(2 * c * d) = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_off_all_cuts : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex_integer_exponents : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_complex : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy_holds_real_integer_exponents : rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy, rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_13Rule014LinearPowerTimesCoshOfQuadraticReductionListCopyNondegenerate_holds_real_integer_exponents
