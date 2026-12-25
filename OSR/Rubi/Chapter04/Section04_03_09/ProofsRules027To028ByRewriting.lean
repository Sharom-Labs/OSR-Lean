module

public import OSR.Calculus
public import OSR.Toolkit.RubiProvenance
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules001To028
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_03_09.ProofsRules001To022
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.Sine
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 12920
  description := "RUBI 4.3.9 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:19" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#19"

/-- integration.rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 13501
  description := "RUBI 4.3.9 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:20" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#20"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.conditions rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.body
    rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.result rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.body →
      Real.cos (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * Real.tan (env "d" + env "e" * w) + env "c" *
          Real.tan (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Real.tan (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Real.tan (env "d" + env "e" * w) + env "c" *
          Real.tan (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Real.tan (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Real.tan (env "d" + env "e" * w) + env "c" *
            Real.tan (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Real.tan (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Real.tan (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.body =
        (env "A" + env "B" * Real.tan (env "d" + env "e" * t)) *
            (env "a" + env "b" * Real.tan (env "d" + env "e" * t) + env "c" *
            Real.tan (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Real.tan (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Real.tan (env "d" + env "e" * t) + env "c" *
            Real.tan (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.conditions rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.body
    rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.result rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.body →
      Complex.cos (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * Complex.tan (env "d" + env "e" * w) + env "c" *
          Complex.tan (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Complex.tan (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Complex.tan (env "d" + env "e" * w) + env "c" *
          Complex.tan (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Complex.tan (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Complex.tan (env "d" + env "e" * w) + env "c" *
            Complex.tan (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Complex.tan (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Complex.tan (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate.body =
        (env "A" + env "B" * Complex.tan (env "d" + env "e" * t)) *
            (env "a" + env "b" * Complex.tan (env "d" + env "e" * t) + env "c" *
            Complex.tan (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate, eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Complex.tan (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Complex.tan (env "d" + env "e" * t) + env "c" *
            Complex.tan (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.conditions rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.body
    rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.result rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * Real.cot (env "d" + env "e" * w) + env "c" *
          Real.cot (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Real.cot (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Real.cot (env "d" + env "e" * w) + env "c" *
          Real.cot (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Real.cot (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Real.cot (env "d" + env "e" * w) + env "c" *
            Real.cot (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Real.cot (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Real.cot (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.body =
        (env "A" + env "B" * Real.cot (env "d" + env "e" * t)) *
            (env "a" + env "b" * Real.cot (env "d" + env "e" * t) + env "c" *
            Real.cot (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Real.cot (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Real.cot (env "d" + env "e" * t) + env "c" *
            Real.cot (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.conditions rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.body
    rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.result rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkp : intValue? (env "n") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp] at h
  have e2p : intValue? (2 * env "n") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n")))
      (.int 0)) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.body →
      Complex.sin (env "d" + env "e" * w) ≠ 0 ∧
          (l < 0 → env "a" + env "b" * Complex.cot (env "d" + env "e" * w) + env "c" *
          Complex.cot (env "d" + env "e" * w) ^ 2 ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_two] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * Complex.cot (env "d" + env "e" * w)) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * Complex.cot (env "d" + env "e" * w) + env "c" *
          Complex.cot (env "d" + env "e" * w) ^ 2) := by
    intro w
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * Complex.cot (env "d" + env "e" * w) ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * Complex.cot (env "d" + env "e" * w) + env "c" *
            Complex.cot (env "d" + env "e" * w) ^ 2) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "A" + env "B" * Complex.cot (env "d" + env "e" * t)) *
            (env "b" + 2 * env "c" * Complex.cot (env "d" + env "e" * t)) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate.body =
        (env "A" + env "B" * Complex.cot (env "d" + env "e" * t)) *
            (env "a" + env "b" * Complex.cot (env "d" + env "e" * t) + env "c" *
            Complex.cot (env "d" + env "e" * t) ^ 2) ^ l := by
      simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate, eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * Complex.cot (env "d" + env "e" * t)) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * Complex.cot (env "d" + env "e" * t) + env "c" *
            Complex.cot (env "d" + env "e" * t) ^ 2)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting_holds_complex_integer_exponents : rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting, rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting])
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
    rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting_holds_real_integer_exponents : rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting, rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewriting])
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
    rubi04_03_09Rule027LinearInTanTimesPowerOfQuadraticInTanRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting_holds_complex_integer_exponents : rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting, rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting])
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
    rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting_holds_real_integer_exponents : rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0))]
    (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting, rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewriting])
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
    rubi04_03_09Rule028LinearInCotTimesPowerOfQuadraticInCotRewritingNondegenerate_holds_real_integer_exponents
