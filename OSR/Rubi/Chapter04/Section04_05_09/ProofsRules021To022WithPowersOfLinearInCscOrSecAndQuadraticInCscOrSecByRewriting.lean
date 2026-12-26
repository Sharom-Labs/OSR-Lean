module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules001To022
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 12602
  description := "RUBI 4.5.9 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:11" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#11"

/-- integration.rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 13505
  description := "RUBI 4.5.9 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p:12" "4 Trig functions/4.5 Secant/4.5.9 trig^m (a+b sec^n+c sec^(2 n))^p.m#12"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.conditions rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.body
    rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.result rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.body →
      Real.cos (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * (Real.cos (env "d" + env "e" * w))⁻¹ + env "c" *
          (Real.cos (env "d" + env "e" * w))⁻¹ ^ 2 ≠ 0) := by
    intro w h
    simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two, RealFunctions.sec] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w))⁻¹) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cos (env "d" + env "e" * w))⁻¹ + env "c" *
          (Real.cos (env "d" + env "e" * w))⁻¹ ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w))⁻¹ ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * w))⁻¹ + env "c" *
            (Real.cos (env "d" + env "e" * w))⁻¹ ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, e2p, RealFunctions.sec, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * (Real.cos (env "d" + env "e" * t))⁻¹) *
            (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t))⁻¹) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e2p, RealFunctions.sec]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate.body =
        (env "A" + env "B" * (Real.cos (env "d" + env "e" * t))⁻¹) *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t))⁻¹ + env "c" *
            (Real.cos (env "d" + env "e" * t))⁻¹ ^ 2) ^ l := by
      simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two, RealFunctions.sec]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t))⁻¹) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t))⁻¹ + env "c" *
            (Real.cos (env "d" + env "e" * t))⁻¹ ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.conditions rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.body
    rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.result rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * (Real.sin (env "d" + env "e" * w))⁻¹ + env "c" *
          (Real.sin (env "d" + env "e" * w))⁻¹ ^ 2 ≠ 0) := by
    intro w h
    simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w))⁻¹) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.sin (env "d" + env "e" * w))⁻¹ + env "c" *
          (Real.sin (env "d" + env "e" * w))⁻¹ ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w))⁻¹ ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * w))⁻¹ + env "c" *
            (Real.sin (env "d" + env "e" * w))⁻¹ ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, e2p, RealFunctions.csc, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * (Real.sin (env "d" + env "e" * t))⁻¹) *
            (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t))⁻¹) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e2p, RealFunctions.csc]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate.body =
        (env "A" + env "B" * (Real.sin (env "d" + env "e" * t))⁻¹) *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t))⁻¹ + env "c" *
            (Real.sin (env "d" + env "e" * t))⁻¹ ^ 2) ^ l := by
      simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t))⁻¹) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t))⁻¹ + env "c" *
            (Real.sin (env "d" + env "e" * t))⁻¹ ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting_holds_real_integer_exponents : rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting, rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule021LinearInSecTimesPowerOfQuadraticInSecRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting_holds_real_integer_exponents : rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting, rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_09Rule022LinearInCscTimesPowerOfQuadraticInCscRewritingNondegenerate_holds_real_integer_exponents
