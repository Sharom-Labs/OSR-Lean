module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")) (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "C", "n"]
  conditions := [.ne (.var "n") (.int (-1)),
    .eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12818
  description := "RUBI 4.1.6 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:27" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#27"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hn2 : (((env "b" * env "B") + (env "c" * env "C")) * env "n") +
      ((env "a" * env "A") * (env "n" + 1)) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm,
        Toolkit.intValue_real_neg_one] at h hn2 hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "b") * env "C")) +
            ((((-1) * env "a") * env "C") * Real.cos ((env "d" + (env "e" * w))))) +
            ((env "a" * env "B") * Real.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) +
            (((((env "b" * env "B") + (env "c" * env "C")) * env "n") +
            ((env "a" * env "A") * (env "n" + 1))) * ((env "a" * (env "n" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.body =
        ((env "A" + (env "B" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Real.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t ((((-1) * env "a") *
        env "C"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "a" * env "B"))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2c : (((env "b" * env "B") + (env "c" * env "C")) * ((m : ℤ) : ℝ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℝ) + 1)) ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination
    · have hdm : ((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Real.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Real.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Real.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Real.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Real.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℝ) -
          env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℝ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℝ) - env "C"*env "e"*P*S*((m : ℤ) : ℝ)) * hr1

theorem rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.conditions rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.body
    rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.result rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.integrals
  intro env hc t hF
  have hr1 : ((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) + ((-1) * (env "c") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hn2 : (((env "b" * env "B") + (env "c" * env "C")) * env "n") +
      ((env "a" * env "A") * (env "n" + 1)) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "e" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "n" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "n" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm,
        Toolkit.intValue_complex_neg_one] at h hn2 hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.result) =
            fun w => ((((((env "B" * env "c") + (((-1) * env "b") * env "C")) +
            ((((-1) * env "a") * env "C") * Complex.cos ((env "d" + (env "e" * w))))) +
            ((env "a" * env "B") * Complex.sin ((env "d" + (env "e" * w))))) *
            (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * w))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * w)))))) ^ (m)) *
            (((env "a" * env "e") * (env "n" + 1)))⁻¹) +
            (((((env "b" * env "B") + (env "c" * env "C")) * env "n") +
            ((env "a" * env "A") * (env "n" + 1))) * ((env "a" * (env "n" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.body =
        ((env "A" + (env "B" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "C" * Complex.sin ((env "d" + (env "e" * t))))) *
        (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m) := by
      simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((env "B" * env "c") +
        (((-1) * env "b") * env "C")))).add ((hasDerivAt_const t ((((-1) * env "a") *
        env "C"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t ((env "a" * env "B"))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdz (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))).add ((hasDerivAt_const t (env "c")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "a" * env "e") * (env "n" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply]
    have hn2c : (((env "b" * env "B") + (env "c" * env "C")) * ((m : ℤ) : ℂ)) +
        ((env "a" * env "A") * (((m : ℤ) : ℂ) + 1)) ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "d" + env "e" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination
    · have hdm : ((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
        (env "c" * Complex.sin ((env "d" + (env "e" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ m =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 1 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 1) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 2 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m + 2) =
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) *
          (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ 3 := by
        have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
            (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0]
      generalize (((env "a" + (env "b" * Complex.cos ((env "d" + (env "e" * t))))) +
          (env "c" * Complex.sin ((env "d" + (env "e" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "d" + env "e" * t) = S at hP ⊢
      generalize Complex.cos (env "d" + env "e" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "B"*env "a"*env "b"*env "e"*P*((m : ℤ) : ℂ) -
          env "C"*env "a"*env "c"*env "e"*P*((m : ℤ) : ℂ)) * hP +
          (-C*env "B"*env "e"*P*((m : ℤ) : ℂ) - env "C"*env "e"*P*S*((m : ℤ) : ℂ)) * hr1

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.6 #27: rewriting as another integral. -/
theorem rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.conditions
      rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.body rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.result
      rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, hn2, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_neg).const_add _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.cos (d + e * v) + c *
    I.sin (d + e * v)) hb1.self_of_nhds ((((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _).fun_add
    ((hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hb1 h1
  generalize P.pow (a + b * I.cos (d + e * t) + c * I.sin (d + e * t)) n = W1 at *
  have hsc1 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize hz1 : a + b * cs1 + c * sn1 = z1 at *
  generalize hw1 : (b * B + c * C) * n + a * A * (n + 1) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_real : rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_complex : rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction_holds_complex_integer_exponents : rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction, rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction_holds_complex : rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction, rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction_holds_real : rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction, rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction_holds_real_integer_exponents : rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction, rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h1 := h (.eq (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "c") (.var "C"))) (.var "n")) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.var "n") (.int 1)))) (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_06Rule033LinearInCosAndSinTimesPowerOfLinearInCosAndSinReductionNondegenerate_holds_real_integer_exponents
