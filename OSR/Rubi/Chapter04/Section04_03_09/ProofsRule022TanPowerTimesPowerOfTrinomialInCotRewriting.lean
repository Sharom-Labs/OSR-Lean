module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules001To028
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_03_09.Lemmas.DoubledExponents
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Tangent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13802
  description := "RUBI 4.3.9 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:16" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.conditions rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧ Real.cos (env "d" + env "e" * w) ≠ 0 ∧
          (mm < 0 → Real.tan (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Real.cot (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cot (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cot (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hx1w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkM, hkn, e2p, hx0w, hx1w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Real.tan (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body =
        (Real.tan (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.conditions rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body →
      Complex.sin (env "d" + env "e" * w) ≠ 0 ∧ Complex.cos (env "d" + env "e" * w) ≠ 0 ∧
          (mm < 0 → Complex.tan (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Complex.cot (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cot (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cot (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hx1w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkM, hkn, e2p, hx0w, hx1w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Complex.tan (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body =
        (Complex.tan (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_09Rule001PowerOfTrinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule002PowerOfTrinomialInCotRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution
  _root_.OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.9 #16: rewriting as another integral. -/
theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.conditions
      rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body
      rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .cot (d + e * x)) n +
      c * P.pow (I.fn .cot (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .cot (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .cot (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_09.real_pow_two_mul

theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_off_all_cuts : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_09.complex_pow_two_mul

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting_holds_complex_integer_exponents : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting_holds_complex : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting_holds_real : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting_holds_real_integer_exponents : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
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
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real_integer_exponents
