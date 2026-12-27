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

/-- integration.rubi04_01_10Rule015LinearTimesSinPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)]
  priority := 12879
  description := "RUBI 4.1.10 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:15" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#15"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.conditions rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc1
  have hn1_1 : env "n" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, h0] at hc1
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body →
      (m < 0 → (env "b" * Real.sin ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emmm2] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emmm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn1_0 hn1_1 ⊢
    try tauto
  · simp only [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + (env "d" * t)) *
        ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emmm2, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result) =
            fun w => (((env "d" * ((env "b" * Real.sin ((env "e" + (env "f" * w))))) ^ (m)) *
            (((env "f") ^ 2 * (env "n") ^ 2))⁻¹) +
            ((((((-1) * env "b") * (env "c" + (env "d" * w))) *
            Real.cos ((env "e" + (env "f" * w)))) *
            ((env "b" * Real.sin ((env "e" + (env "f" * w))))) ^ (m - 1)) *
            ((env "f" * env "n"))⁻¹)) + (((env "b") ^ 2 * (env "n" + (-1))) * (env "n")⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emmm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body =
        (env "c" + (env "d" * t)) * ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m) := by
      simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "b" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t ((((env "f") ^ 2 * (env "n") ^ 2))⁻¹))).add (((((hasDerivAt_const t (((-1) * env "b"))).mul ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((env "f" * env "n"))⁻¹)))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn1_1c : ((m : ℤ) : ℝ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn1_1c
    · have hdmm : (env "b" * Real.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 1) =
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.sin ((env "e" + (env "f" * t))))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m) =
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.sin ((env "e" + (env "f" * t))))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.sin ((env "e" + (env "f" * t))))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Real.sin ((env "e" + (env "f" * t))))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "b" * Real.sin ((env "e" + (env "f" * t))))) ^ (m - 2) = Pm
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "c"*env "f"^2*Pm*((m : ℤ) : ℝ)^2 +
          env "b"^2*env "c"*env "f"^2*Pm*((m : ℤ) : ℝ) -
          env "b"^2*env "d"*env "f"^2*Pm*t*((m : ℤ) : ℝ)^2 +
          env "b"^2*env "d"*env "f"^2*Pm*t*((m : ℤ) : ℝ)) * hP

set_option maxHeartbeats 1000000 in
theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.conditions rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hc1 :=
      hc (.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate])
  have hn1_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc1
  have hn1_1 : env "n" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, h0] at hc1
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body →
      (m < 0 → (env "b" * Complex.sin ((env "e" + (env "f" * w)))) ≠ 0) := by
    intro w h
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emmm2] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emmm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn1_0 hn1_1 ⊢
    try tauto
  · simp only [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + (env "d" * t)) *
        ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emmm2, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result) =
            fun w => (((env "d" * ((env "b" * Complex.sin ((env "e" + (env "f" * w))))) ^ (m)) *
            (((env "f") ^ 2 * (env "n") ^ 2))⁻¹) +
            ((((((-1) * env "b") * (env "c" + (env "d" * w))) *
            Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "b" * Complex.sin ((env "e" + (env "f" * w))))) ^ (m - 1)) *
            ((env "f" * env "n"))⁻¹)) + (((env "b") ^ 2 * (env "n" + (-1))) * (env "n")⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emmm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body =
        (env "c" + (env "d" * t)) * ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m) :=
        by
      simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    obtain hBm0 := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t ((((env "f") ^ 2 * (env "n") ^ 2))⁻¹))).add (((((hasDerivAt_const t (((-1) * env "b"))).mul ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t)))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ (hdzm (m - 1) (by omega))) ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))))).mul (hasDerivAt_const t (((env "f" * env "n"))⁻¹)))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      show m - 1 - 1 = m -
          2 by ring]
    have hn1_1c : ((m : ℤ) : ℂ) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn1_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      exact absurd (by norm_num) hn1_1c
    · have hdmm : (env "b" * Complex.sin ((env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ m - 2 := by
        by_cases hm : m < 0
        · exact Or.inl (hBm0 hm)
        · exact Or.inr (by omega)
      have el1m : ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 1) =
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) (m - 2) 1 hdmm
        rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
      have el2m : ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m) =
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) (m - 2) 2 hdmm
        rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
      have el3m : ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 1) =
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) (m - 2) 3 hdmm
        rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have el4m : ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m + 2) =
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) *
          ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ 4 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) (m - 2) 4 hdmm
        rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [el1m, el2m]
      generalize ((env "b" * Complex.sin ((env "e" + (env "f" * t))))) ^ (m - 2) = Pm
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "b"^2*env "c"*env "f"^2*Pm*((m : ℤ) : ℂ)^2 +
          env "b"^2*env "c"*env "f"^2*Pm*((m : ℤ) : ℂ) -
          env "b"^2*env "d"*env "f"^2*Pm*t*((m : ℤ) : ℂ)^2 +
          env "b"^2*env "d"*env "f"^2*Pm*t*((m : ℤ) : ℂ)) * hP

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.10 #15: lowering `n` by 2. -/
theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.conditions
      rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.body rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.result
      rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).mul_const _).fun_add
    ((((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hd1 hd2 h1 hp1 hp2
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hb1_b : b ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_real : rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_10Rule015LinearTimesSinPowerReduction_holds_complex_integer_exponents : rubi04_01_10Rule015LinearTimesSinPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule015LinearTimesSinPowerReduction_holds_complex : rubi04_01_10Rule015LinearTimesSinPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_10Rule015LinearTimesSinPowerReduction_holds_real : rubi04_01_10Rule015LinearTimesSinPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_10Rule015LinearTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_10Rule015LinearTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction, rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule015LinearTimesSinPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule015LinearTimesSinPowerReductionNondegenerate_holds_real_integer_exponents
