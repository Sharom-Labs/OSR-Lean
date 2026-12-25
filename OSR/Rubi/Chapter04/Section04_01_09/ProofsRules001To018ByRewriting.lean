module

public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules001To046
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: proofs (core v2 layout, docs/core-v2.md) -/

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
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_09Rule001PowerOfTrinomialInSinRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13094
  description := "RUBI 4.1.9 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:1" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#1"

/-- integration.rubi04_01_09Rule002PowerOfTrinomialInCosRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 12861
  description := "RUBI 4.1.9 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:2" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#2"

/-- integration.rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 12631
  description := "RUBI 4.1.9 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:5" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#5"

/-- integration.rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 12723
  description := "RUBI 4.1.9 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p:6" "4 Trig functions/4.1 Sine/4.1.9 trig^m (a+b sin^n+c sin^(2 n))^p.m#6"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.conditions rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.body
    rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.result rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.body →
      (k < 0 → Real.sin (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.sin (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.sin (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkn, e2p]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "d" + env "e" * t)) ^ k + env "c" *
        (Real.sin (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, eval, FieldInterpretation.real, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.conditions rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.body
    rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.result rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.body →
      (k < 0 → Complex.sin (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.sin (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.sin (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkn, e2p]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.body =
        (env "a" + env "b" * (Complex.sin (env "d" + env "e" * t)) ^ k + env "c" *
        (Complex.sin (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, eval, FieldInterpretation.complex, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.conditions rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.body
    rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.result rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.body →
      (k < 0 → Real.cos (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cos (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cos (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkn, e2p]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.body =
        (env "a" + env "b" * (Real.cos (env "d" + env "e" * t)) ^ k + env "c" *
        (Real.cos (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, eval, FieldInterpretation.real, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.conditions rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.body
    rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.result rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.body →
      (k < 0 → Complex.cos (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cos (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cos (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkn, e2p]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.body =
        (env "a" + env "b" * (Complex.cos (env "d" + env "e" * t)) ^ k + env "c" *
        (Complex.cos (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, eval, FieldInterpretation.complex, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.conditions rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.body
    rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.result rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.body →
      (mm < 0 → Real.sin (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Real.sin (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.sin (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.sin (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkM, hkn, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Real.sin (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.body =
        (Real.sin (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.sin (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.conditions rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.body
    rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.result rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.body →
      (mm < 0 → Complex.sin (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Complex.sin (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.sin (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.sin (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkM, hkn, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Complex.sin (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.body =
        (Complex.sin (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.sin (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.sin (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.sin (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.conditions rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.body
    rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.result rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.body →
      (mm < 0 → Real.cos (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Real.cos (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cos (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cos (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkM, hkn, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Real.cos (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.body =
        (Real.cos (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cos (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_complex_integer_exponents : rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.conditions rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.body
    rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.result rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.body →
      (mm < 0 → Complex.cos (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Complex.cos (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cos (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cos (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkM, hkn, e2p] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Complex.cos (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.body =
        (Complex.cos (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.cos (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.cos (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cos (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.9 #1: a perfect square, with an integer outer exponent. -/
theorem rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.conditions
      rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.body rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.result
      rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.sin (d + e * x)) n) : P.pow (I.sin (d + e * x)) (2 * n) =
    P.pow (I.sin (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.sin (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.sin (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.sin (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.sin (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.sin (d + e * t)) n + c * P.pow (I.sin (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_real : rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_complex : rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

/-- 4.1.9 #2: a perfect square, with an integer outer exponent. -/
theorem rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.conditions
      rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.body rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.result
      rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.cos (d + e * x)) n) : P.pow (I.cos (d + e * x)) (2 * n) =
    P.pow (I.cos (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.cos (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.cos (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.cos (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.cos (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.cos (d + e * t)) n + c * P.pow (I.cos (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_real : rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_complex : rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

/-- 4.1.9 #5: a perfect square, with an integer outer exponent. -/
theorem rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.conditions
      rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.body rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.result
      rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hbm, ⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.sin (d + e * x)) n) : P.pow (I.sin (d + e * x)) (2 * n) =
    P.pow (I.sin (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.sin (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.sin (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.sin (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hbm, hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.sin (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.sin (d + e * t)) n + c * P.pow (I.sin (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_real : rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_complex : rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

/-- 4.1.9 #6: a perfect square, with an integer outer exponent. -/
theorem rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.conditions
      rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.body rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.result
      rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hbm, ⟨hb1, -⟩, hb2⟩ := hF
  obtain ⟨rfl, he1, ⟨k, hk⟩, ⟨h4, hc⟩, h4p, hcp⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hW (x : 𝕜) (h : P.powDefined (I.cos (d + e * x)) n) : P.pow (I.cos (d + e * x)) (2 * n) =
    P.pow (I.cos (d + e * x)) n ^ 2 := by
    have h := (al.mul_int _ _ 2 h).2
    rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h
    rw [h]
    exact zpow_ofNat _ _
  have hz (x : 𝕜) (h1 : P.powDefined (I.cos (d + e * x)) n)
      (h2 : P.powDefined (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x))
        (2 * n)) k) :
      b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := by
    have h0 := K.ne_zero _ _ h2
    rw [hW x h1] at h0
    have hc0 := K.ne_zero _ _ hc
    intro h
    have h3 : (4 * c) * (a + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos (d + e * x)) n ^ 2)
      = 0 := by
      linear_combination (b + 2 * c * P.pow (I.cos (d + e * x)) n) * h - he1
    exact (mul_ne_zero (mul_ne_zero (K.ne_zero _ _ h4) hc0) h0) h3
  have e2 : (2 * (k : 𝕜)) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.cos (d + e * x)) n) (2 * k) :=
    (hb1.and hb2).mono fun x h => e2 ▸ K.int_defined _ _ (hz x h.1 h.2)
  refine ⟨⟨hbm, hb1, hd1⟩, fun Φ h1 => ⟨⟨⟨h4, hc⟩, Or.inl ⟨h4p, hcp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hsq : (b + 2 * c * P.pow (I.cos (d + e * t)) n) ^ 2 =
      4 * c * (a + b * P.pow (I.cos (d + e * t)) n + c * P.pow (I.cos (d + e * t)) n ^ 2) := by
    linear_combination he1
  rw [e2, hW t hb1.self_of_nhds]
  simp only [K.pow_int] at *
  rw [zpow_mul, zpow_ofNat, hsq, mul_zpow, mul_zpow]
  field_simp

theorem rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_real : rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_complex : rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.conditions rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.body rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.result rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := I.sin (d + e * x)) (e := 2 * n) (r := P.pow (I.sin
      (d + e * x)) n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H10 ⊢
  have hn2 : 2 * P.pow (I.sin (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
        (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) * ((2 * P.pow (I.sin
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow
      (I.sin (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.sin
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.sin (d + e * x)) n + c * P.pow (I.sin
          (d + e * x)) n ^ 2 = (2 * P.pow (I.sin (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.sin (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.sin (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.sin (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := b + 2 * c * P.pow (I.sin (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.sin (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.sin (d + e * x)) n = (2 * P.pow (I.sin
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨H7, H8, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_real : rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .real := rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .complex := rubi04_01_09Rule017CosPowerTimesPowerOfTrinomialInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.conditions rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.body rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.result rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H5)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := I.cos (d + e * x)) (e := 2 * n) (r := P.pow (I.cos
      (d + e * x)) n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := 4) (e := (k1 : 𝕜)) (r := (4 : 𝕜) ^ k1) k1 (by norm_num)
      (by push_cast; ring) (by
      rw [show 4 = (4 : 𝕜) by ring, ])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H5)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H10 ⊢
  have hn2 : 2 * P.pow (I.cos (d + e * x)) n * c + b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
        (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) * ((2 * P.pow (I.cos
        (d + e * x)) n * c + b) / (4 * c)) by
        (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 * k1) = ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : (4 : 𝕜) ^ (-k1) = ((4 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow
      (I.cos (d + e * x)) n ^ 2) (e := (k1 : 𝕜)) (r := ((2 * P.pow (I.cos
      (d + e * x)) n * c + b) ^ k1) ^ 2 * ((4 : 𝕜) ^ k1)⁻¹ * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * P.pow (I.cos (d + e * x)) n + c * P.pow (I.cos
          (d + e * x)) n ^ 2 = (2 * P.pow (I.cos (d + e * x)) n * c + b) ^ (2 : ℤ) * (4 : 𝕜) ^
          (-1 : ℤ) * c ^ (-1 : ℤ) by
          (generalize P.pow (I.cos (d + e * x)) n = X4 at *; field_simp <;> ring), mul_zpow,
            mul_zpow, ← zpow_mul (2 * P.pow (I.cos (d + e * x)) n * c + b), ← zpow_mul (4 : 𝕜),
            ← zpow_mul c, show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b + 2 * c * P.pow (I.cos (d + e * x)) n ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := b + 2 * c * P.pow (I.cos (d + e * x)) n) (e := 2 * (k1 : 𝕜)) (r :=
      ((2 * P.pow (I.cos (d + e * x)) n * c + b) ^ k1) ^ 2) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b + 2 * c * P.pow (I.cos (d + e * x)) n = (2 * P.pow (I.cos
          (d + e * x)) n * c + b) by ring, hz1])
  simp only [hp4.2, hp5.2, and_true]
  refine ⟨⟨H7, H8, hp5.1⟩, ⟨⟨hp2.1, hp3.1⟩, mul_ne_zero ((zpow_ne_zero k1 (by norm_num)))
      ((zpow_ne_zero k1 H5))⟩, ?_⟩
  ring

theorem rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_real : rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .real := rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .complex := rubi04_01_09Rule018SinPowerTimesPowerOfTrinomialInCosRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_09Rule001PowerOfTrinomialInSinRewriting_holds_complex_integer_exponents : rubi04_01_09Rule001PowerOfTrinomialInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting, rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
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
    rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_09Rule001PowerOfTrinomialInSinRewriting_holds_complex : rubi04_01_09Rule001PowerOfTrinomialInSinRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting, rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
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
    rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_09Rule001PowerOfTrinomialInSinRewriting_holds_real : rubi04_01_09Rule001PowerOfTrinomialInSinRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting, rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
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
    rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_09Rule001PowerOfTrinomialInSinRewriting_holds_real_integer_exponents : rubi04_01_09Rule001PowerOfTrinomialInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting, rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule001PowerOfTrinomialInSinRewriting])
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
    rubi04_01_09Rule001PowerOfTrinomialInSinRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_09Rule002PowerOfTrinomialInCosRewriting_holds_complex_integer_exponents : rubi04_01_09Rule002PowerOfTrinomialInCosRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting, rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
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
    rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_09Rule002PowerOfTrinomialInCosRewriting_holds_complex : rubi04_01_09Rule002PowerOfTrinomialInCosRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting, rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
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
    rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_09Rule002PowerOfTrinomialInCosRewriting_holds_real : rubi04_01_09Rule002PowerOfTrinomialInCosRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting, rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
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
    rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_09Rule002PowerOfTrinomialInCosRewriting_holds_real_integer_exponents : rubi04_01_09Rule002PowerOfTrinomialInCosRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting, rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule002PowerOfTrinomialInCosRewriting])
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
    rubi04_01_09Rule002PowerOfTrinomialInCosRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting_holds_complex_integer_exponents : rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting, rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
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
    rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting_holds_complex : rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting, rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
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
    rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting_holds_real : rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting, rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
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
    rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting_holds_real_integer_exponents : rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting, rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewriting])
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
    rubi04_01_09Rule007SinPowerTimesPowerOfTrinomialInSinRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting_holds_complex_integer_exponents : rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting, rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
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
    rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting_holds_complex : rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting, rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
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
    rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting_holds_real : rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting, rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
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
    rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting_holds_real_integer_exponents : rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting, rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewriting])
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
    rubi04_01_09Rule008CosPowerTimesPowerOfTrinomialInCosRewritingNondegenerate_holds_real_integer_exponents
