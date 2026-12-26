module

public import OSR.FractionalPower.Functions
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To053
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion_holds_real_integer_exponents : rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.Holds .real := by
  intro env guards t source
  have h1 := guards _ (show rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.conditions[0]! ∈ rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.conditions by simp [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion])
  have h2 := guards _ (show rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.conditions[1]! ∈ rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.conditions by simp [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion])
  norm_num [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion,Condition.Holds,Defined,eval,FieldInterpretation.real] at h1 h2
  have ang := Section04_07_04.linear_eq_two_mul_linear (t:=t) h2.1 h1 h2.2
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      norm_num [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion, Defined, eval, FieldInterpretation.real] at hv ⊢ <;> exact hv
  · intro Φ hΦ
    have d1 := hΦ _ (show rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.integrals[0]! ∈ rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.integrals by simp [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion])
    have d2 := hΦ _ (show rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.integrals[1]! ∈ rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion.integrals by simp [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion])
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion,Defined,eval,FieldInterpretation.real]
    · norm_num [rubi04_07_04Rule032CosSquaredTimesSinSquaredTimesSinPowerExpansion,eval,FieldInterpretation.real,assignmentWithIntegralValues] at d1 d2 ⊢
      have doubled : Real.cos (env "c" + env "d"*t) = 2*(Real.cos (env "a" + env "b"*t))^2-1 := by rw [ang,Real.cos_two_mul]
      rw [doubled] at d2
      have eq := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
      convert (d1.const_mul (1/4)).add ((d2.const_mul (1/4)).neg) using 1
      all_goals first
        | (solve | ring)
        | cases hp : intValue? (env "p") with
          | none => simp [hp] <;> ring
          | some p =>
            try simp only [hp]
            linear_combination (env "g" * Real.sin (env "c" + env "d" * t)) ^ p * (Real.cos (env "a" + env "b" * t))^2 * eq

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.app2 .mul (.pow (.var "e") (.var "p")) (.pow (.var "f") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.var "e") (.var "p")) (.pow (.var "f") (.var "p"))) (.int 0)]
  priority := 12913
  description := "RUBI 4.7.4 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:31" "4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m#31"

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

theorem rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_real_integer_exponents : rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.conditions rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.body
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.result rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Real.sin (env "c" + env "d" * w) = 2 * Real.sin (env "a" + env "b" * w) *
      Real.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Real.sin_two_mul]
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp] at h
  have hW0 : (l < 0 → env "e" ≠ 0) ∧ (l < 0 → env "f" ≠ 0) ∧ env "e" ^ l ≠ 0 ∧ env "f" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.var "p")) (.pow (.var "f") (.var "p")))
      (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] at h
    tauto
  obtain ⟨hle, hlf, hel, hfl⟩ := hW0
  have emp : intValue? (env "m" + env "p") = some (m + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkm, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have enp : intValue? (env "n" + env "p") = some (k + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkn, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.body →
      (m < 0 → env "e" * Real.cos (env "a" + env "b" * w) ≠ 0) ∧
      (k < 0 → env "f" * Real.sin (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Real.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkn, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hCw, hSw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Real.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Real.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (m + l < 0 → env "e" * Real.cos (env "a" + env "b" * w) ≠ 0) ∧
        (k + l < 0 → env "f" * Real.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (show m < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hCw h1
        · exact mul_ne_zero (hle h1) (hc0 h1)
      · rcases (show k < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hSw h1
        · exact mul_ne_zero (hlf h1) (hs0 h1)
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, FieldInterpretation.real, emp, enp]
    tauto
  · filter_upwards with w
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp] at *
    tauto
  · simp only [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * Real.cos (env "a" + env "b" * t)) ^ (m + l) *
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ (k + l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emp, enp]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.result) = fun w => (2 : ℝ) ^ l * (env "e" ^ l * env "f" ^ l)⁻¹ *
            Φ "I1" w := by
      funext w
      simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.body =
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ m *
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ k *
        (Real.sin (env "c" + env "d" * t)) ^ l := by
      simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkn, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hC0, hS0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Real.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Real.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eC : (env "e" * Real.cos (env "a" + env "b" * t)) ^ (m + l) =
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ m *
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "e" * Real.cos (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ m < 0 := fun hm => hC0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hc0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hle hl)
            · exact h)
        omega
      · left; exact h0
    have eS : (env "f" * Real.sin (env "a" + env "b" * t)) ^ (k + l) =
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ k *
        (env "f" * Real.sin (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "f" * Real.sin (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ k < 0 := fun hm => hS0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hs0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hlf hl)
            · exact h)
        omega
      · left; exact h0
    rw [eC, eS, hZ t]
    simp only [mul_zpow]
    field_simp

theorem rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.conditions rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.body
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.result rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h
    exact h.2
  have hb : env "b" ≠ 0 := by
    intro h0; rw [h0, inv_zero, mul_zero] at hdb; norm_num at hdb
  have hd : env "d" = 2 * env "b" := by field_simp at hdb; linear_combination hdb
  have hcc : env "c" = 2 * env "a" := by
    have : env "b" * (env "c" - 2 * env "a") = 0 := by rw [hd] at hrel; linear_combination hrel
    linear_combination (mul_eq_zero.mp this).resolve_left hb
  have hZ : ∀ w, Complex.sin (env "c" + env "d" * w) = 2 * Complex.sin (env "a" + env "b" * w) *
      Complex.cos (env "a" + env "b" * w) := by
    intro w
    rw [show env "c" + env "d" * w = 2 * (env "a" + env "b" * w) by rw [hcc, hd]; ring,
        Complex.sin_two_mul]
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn, hkp] at h
  have hW0 : (l < 0 → env "e" ≠ 0) ∧ (l < 0 → env "f" ≠ 0) ∧ env "e" ^ l ≠ 0 ∧ env "f" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "e") (.var "p")) (.pow (.var "f") (.var "p")))
      (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] at h
    tauto
  obtain ⟨hle, hlf, hel, hfl⟩ := hW0
  have emp : intValue? (env "m" + env "p") = some (m + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkm, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have enp : intValue? (env "n" + env "p") = some (k + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkn, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.body →
      (m < 0 → env "e" * Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
      (k < 0 → env "f" * Complex.sin (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Complex.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkn, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hCw, hSw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Complex.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Complex.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (m + l < 0 → env "e" * Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
        (k + l < 0 → env "f" * Complex.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (show m < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hCw h1
        · exact mul_ne_zero (hle h1) (hc0 h1)
      · rcases (show k < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hSw h1
        · exact mul_ne_zero (hlf h1) (hs0 h1)
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, FieldInterpretation.complex, emp, enp]
    tauto
  · filter_upwards with w
    simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp] at *
    tauto
  · simp only [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * Complex.cos (env "a" + env "b" * t)) ^ (m + l) *
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ (k + l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emp, enp]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.result) = fun w => (2 : ℂ) ^ l * (env "e" ^ l * env "f" ^ l)⁻¹ *
            Φ "I1" w := by
      funext w
      simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.body =
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ m *
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ k *
        (Complex.sin (env "c" + env "d" * t)) ^ l := by
      simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, hkn, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hC0, hS0, hZ0⟩ := hD t hF.self_of_nhds
    have hc0t : l < 0 → Complex.cos (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have hs0t : l < 0 → Complex.sin (env "a" + env "b" * t) ≠ 0 :=
        fun hl h0 => hZ0 hl (by rw [hZ t, h0]; ring)
    have eC : (env "e" * Complex.cos (env "a" + env "b" * t)) ^ (m + l) =
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ m *
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "e" * Complex.cos (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ m < 0 := fun hm => hC0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hc0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hle hl)
            · exact h)
        omega
      · left; exact h0
    have eS : (env "f" * Complex.sin (env "a" + env "b" * t)) ^ (k + l) =
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ k *
        (env "f" * Complex.sin (env "a" + env "b" * t)) ^ l := by
      apply zpow_add'
      by_cases h0 : env "f" * Complex.sin (env "a" + env "b" * t) = 0
      · right
        have hm : ¬ k < 0 := fun hm => hS0 hm h0
        have hl : ¬ l < 0 := fun hl => by
          have := hs0t hl
          exact this (by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (hlf hl)
            · exact h)
        omega
      · left; exact h0
    rw [eC, eS, hZ t]
    simp only [mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #31: a double angle, with an integer power of `sin (c + d x)`. -/
theorem rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.conditions
      rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.body rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.result
      rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb3⟩, hb2⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, ⟨k, hk⟩, ⟨he, hf⟩, hep, hfp⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hd : d = 2 * b := by
    field_simp at he2
    linear_combination he2
  subst hd
  have hc : c = 2 * a := mul_left_cancel₀ hn1 (by linear_combination he1)
  subst hc
  have hs (x : 𝕜) : I.sin (2 * a + 2 * b * x) = 2 * I.sin (a + b * x) * I.cos (a + b * x) :=
    (fc.double _ (a + b * x) (by ring)).2
  simp only [hs] at hb2 ⊢
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  refine ⟨⟨hb1.mono fun x h => K.shift_defined _ _ k h, hb3.mono fun x h => K.shift_defined _ _ k
    h⟩,
    fun Φ h1 => ⟨⟨K.int_defined _ _ two_ne_zero, ⟨he, hf⟩, Or.inl ⟨hep, hfp⟩⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_int _ _ _ hb10, K.pow_add_int _ _ _ hb30]
  simp only [K.pow_int, mul_zpow] at *
  field_simp

theorem rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_real : rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_complex : rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #26: lowering `p` by 1. -/
theorem rubi04_07_04Rule026SinPowerOverCosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule026SinPowerOverCosRewriting.conditions
      rubi04_07_04Rule026SinPowerOverCosRewriting.body rubi04_07_04Rule026SinPowerOverCosRewriting.result
      rubi04_07_04Rule026SinPowerOverCosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule026SinPowerOverCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn2 at *
  generalize I.cos (a + b * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_07_04Rule026SinPowerOverCosRewriting_holds_real : rubi04_07_04Rule026SinPowerOverCosRewriting.HoldsForAllExponents .real :=
  rubi04_07_04Rule026SinPowerOverCosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule026SinPowerOverCosRewriting_holds_complex : rubi04_07_04Rule026SinPowerOverCosRewriting.HoldsForAllExponents .complex :=
  rubi04_07_04Rule026SinPowerOverCosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.7.4 #27: lowering `p` by 1. -/
theorem rubi04_07_04Rule027SinPowerOverSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule027SinPowerOverSinRewriting.conditions
      rubi04_07_04Rule027SinPowerOverSinRewriting.body rubi04_07_04Rule027SinPowerOverSinRewriting.result
      rubi04_07_04Rule027SinPowerOverSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule027SinPowerOverSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hi1⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn2 at *
  generalize I.cos (a + b * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_07_04Rule027SinPowerOverSinRewriting_holds_real : rubi04_07_04Rule027SinPowerOverSinRewriting.HoldsForAllExponents .real :=
  rubi04_07_04Rule027SinPowerOverSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule027SinPowerOverSinRewriting_holds_complex : rubi04_07_04Rule027SinPowerOverSinRewriting.HoldsForAllExponents .complex :=
  rubi04_07_04Rule027SinPowerOverSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.7.4 #34: closed form. -/
theorem rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm.conditions
      rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm.body rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm.result := by
  intro env hcs t hF
  simp [rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, he3, hn2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => f * I.sin (a + b * v))
    hd2.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hbc.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + 1) = P.pow (e * I.cos (a + b * t)) m *
    (e * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * I.sin (a + b * t)) (n + 1) = P.pow (f * I.sin (a + b * t)) n *
    (f * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + 1) = W1 at *
  generalize P.pow (f * I.sin (a + b * t)) (n + 1) = W2 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W3 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc7 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm_holds_real : rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm.HoldsForAllExponents .real :=
  rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm_holds_complex : rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm.HoldsForAllExponents .complex :=
  rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.7.4 #35: lowering `m` by 4 and raising `p` by 2. -/
theorem rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction.conditions
      rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction.body rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction.result
      rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, ho1, hl1, hn2, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.sin (a + b * v)) hbb.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hd4.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.cos (a + b * t)) (m + (-4)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + (-4)) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W4 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W7 at *
  have hsc7 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc9 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction_holds_real : rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction_holds_complex : rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule037CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #36: lowering `m` by 4 and raising `p` by 2. -/
theorem rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction.conditions
      rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction.body rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction.result
      rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, ho1, hl1, hn2, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.cos (a + b * v)) hbb.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hd4.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.sin (a + b * t)) (m + (-4)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + (-4)) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W3 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W4 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  generalize P.pow (f * I.cos (a + b * t)) n = W7 at *
  have hsc7 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc9 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction_holds_real : rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction_holds_complex : rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule038TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #37: lowering `m` by 2 and raising `p` by 2. -/
theorem rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction.conditions
      rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction.body rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction.result
      rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, hn2, hn3, hi1, hi2, hi3, -⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => f * I.sin (a + b * v))
    hbb.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W3 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p + 2 = w1 at *
  generalize hw2 : n + p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction_holds_real : rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction_holds_complex : rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule039CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #38: lowering `m` by 2 and raising `p` by 2. -/
theorem rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction.conditions
      rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction.body rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction.result
      rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, hn2, hn3, hi1, hi2, hi3, -⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => f * I.cos (a + b * v))
    hbb.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.sin (c + d * t)) (p + 2) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W2 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + 2) = W3 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  generalize P.pow (f * I.cos (a + b * t)) n = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p + 2 = w1 at *
  generalize hw2 : n + p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction_holds_real : rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction_holds_complex : rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule040TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #39: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction.conditions
      rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction.body rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction.result
      rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, hn2, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.sin (a + b * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-1)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * I.sin (a + b * t)) (n + 1) = P.pow (f * I.sin (a + b * t)) n *
    (f * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * I.sin (a + b * t)) (n + 2) = P.pow (f * I.sin (a + b * t)) n *
    (f * I.sin (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-1)) = W1 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W2 at *
  generalize P.pow (f * I.sin (a + b * t)) (n + 1) = W3 at *
  generalize P.pow (f * I.sin (a + b * t)) (n + 2) = W4 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W5 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W6 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W7 at *
  have hsc7 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc9 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction_holds_real : rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction_holds_complex : rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #40: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction.conditions
      rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction.body rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction.result
      rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hl2, hn2, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.cos (a + b * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.cos (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.cos (a + b * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-1)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * I.cos (a + b * t)) (n + 1) = P.pow (f * I.cos (a + b * t)) n *
    (f * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * I.cos (a + b * t)) (n + 2) = P.pow (f * I.cos (a + b * t)) n *
    (f * I.cos (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-1)) = W1 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W2 at *
  generalize P.pow (f * I.cos (a + b * t)) (n + 1) = W3 at *
  generalize P.pow (f * I.cos (a + b * t)) (n + 2) = W4 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W5 at *
  generalize P.pow (f * I.cos (a + b * t)) n = W6 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W7 at *
  have hsc7 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc9 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction_holds_real : rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction_holds_complex : rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #41: lowering `m` by 2. -/
theorem rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction.conditions
      rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction.body rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction.result
      rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.sin (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-1)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * I.sin (a + b * t)) (n + 1) = P.pow (f * I.sin (a + b * t)) n *
    (f * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + (-1)) = W1 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W2 at *
  generalize P.pow (f * I.sin (a + b * t)) (n + 1) = W3 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W4 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction_holds_real : rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction_holds_complex : rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule043CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #42: lowering `m` by 2. -/
theorem rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction.conditions
      rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction.body rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction.result
      rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.cos (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.cos (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-1)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * I.cos (a + b * t)) (n + 1) = P.pow (f * I.cos (a + b * t)) n *
    (f * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + (-1)) = W1 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W2 at *
  generalize P.pow (f * I.cos (a + b * t)) (n + 1) = W3 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W4 at *
  generalize P.pow (f * I.cos (a + b * t)) n = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction_holds_real : rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction_holds_complex : rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule044TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #43: raising `m` by 1 and lowering `n` by 1 and `p` by 1. -/
theorem rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction.conditions
      rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction.body rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction.result
      rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, ho1, ho2, hn2, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.sin (a + b * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (f * I.sin (a + b * t)) (n + (-1)) = P.pow (f * I.sin (a + b * t)) n /
    (f * I.sin (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (e * I.cos (a + b * t)) (m + 1) = P.pow (e * I.cos (a + b * t)) m *
    (e * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (f * I.sin (a + b * t)) (n + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W2 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + 1) = W3 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction_holds_real : rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction_holds_complex : rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #44: raising `m` by 1 and lowering `n` by 1 and `p` by 1. -/
theorem rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction.conditions
      rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction.body rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction.result
      rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, ho1, ho2, hn2, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.cos (a + b * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.cos (a + b * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (f * I.cos (a + b * t)) (n + (-1)) = P.pow (f * I.cos (a + b * t)) n /
    (f * I.cos (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (e * I.sin (a + b * t)) (m + 1) = P.pow (e * I.sin (a + b * t)) m *
    (e * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (f * I.cos (a + b * t)) (n + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W2 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + 1) = W3 at *
  generalize P.pow (f * I.cos (a + b * t)) n = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction_holds_real : rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction_holds_complex : rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #47: raising `m` by 2. -/
theorem rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction.conditions
      rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction.body rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction.result
      rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hn3, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => f * I.sin (a + b * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hbc.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + 1) = P.pow (e * I.cos (a + b * t)) m *
    (e * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * I.sin (a + b * t)) (n + 1) = P.pow (f * I.sin (a + b * t)) n *
    (f * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * I.cos (a + b * t)) (m + 2) = P.pow (e * I.cos (a + b * t)) m *
    (e * I.cos (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + 1) = W1 at *
  generalize P.pow (f * I.sin (a + b * t)) (n + 1) = W2 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + 2) = W3 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W4 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p + 2 = w1 at *
  generalize hw2 : m + p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction_holds_real : rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction_holds_complex : rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule049CosPowerTimesTwoSinPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.7.4 #48: raising `m` by 2. -/
theorem rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.conditions
      rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.body rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.result
      rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hn3, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.cos (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => f * I.cos (a + b * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hbc.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + 1) = P.pow (e * I.sin (a + b * t)) m *
    (e * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * I.cos (a + b * t)) (n + 1) = P.pow (f * I.cos (a + b * t)) n *
    (f * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * I.sin (a + b * t)) (m + 2) = P.pow (e * I.sin (a + b * t)) m *
    (e * I.sin (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + 1) = W1 at *
  generalize P.pow (f * I.cos (a + b * t)) (n + 1) = W2 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + 2) = W3 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W4 at *
  generalize P.pow (f * I.cos (a + b * t)) n = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p + 2 = w1 at *
  generalize hw2 : m + p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_real : rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_complex : rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .complex :=
  rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting_holds_complex_integer_exponents : rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "e") (.var "p")) (.pow (.var "f") (.var "p"))) (.int 0))]
    (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting, rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 h3 ⊢ <;>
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
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting_holds_complex : rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "e") (.var "p")) (.pow (.var "f") (.var "p"))) (.int 0))]
    (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting, rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 h3 ⊢ <;>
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
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting_holds_real : rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "e") (.var "p")) (.pow (.var "f") (.var "p"))) (.int 0))]
    (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting, rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting_holds_real_integer_exponents : rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "e") (.var "p")) (.pow (.var "f") (.var "p"))) (.int 0))]
    (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting, rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingNondegenerate_holds_real_integer_exponents

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 4.7.4 #28, with absolute values -/
def rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm : CalculusRule :=
  { rubi04_07_04Rule030CosPowerTimesSinPowerRewriting with
    id := "integration.rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p")) (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p"))) (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app1 .abs (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))) (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p"))))]
    description := "RUBI 4.7.4 #28, with absolute values" }

/-- The heads `rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm.heads : List HeadSemantics := []

theorem rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm.heads rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  simp only [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingRealForm] at hc h0 ⊢
  slope_values [rubi04_07_04Rule030CosPowerTimesSinPowerRewriting] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" = m, env "p" = p at *
  have h1 : b * c + -1 * a * d = 0 := hc.1
  have b0 : b ≠ 0 := hc.2.1.1
  have h2 : d * b⁻¹ = 2 := hc.2.1.2
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hs : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).sin (c + d * x) = 2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) := fun x => by
    rw [← L.fn.sin_two]
    congr 1
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  simp only [hs, abs_pos, ne_eq, abs_eq_zero, true_and, and_true] at h0 ⊢
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => g * (2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x))) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) (κ := 2 * g) (p := p) (t := t)
    (cS.mul cC) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K * (|e| ^ p)⁻¹, hK.mono fun x ⟨w0, hscale⟩ hF => ?_⟩
  beta_reduce at w0 hscale
  have s0 := left_ne_zero_of_mul w0
  have c0 := right_ne_zero_of_mul w0
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hF
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) = C at *
  have s1 := abs_rpow_ne s0 p; have c1 := abs_rpow_ne c0 p; have e1 := abs_rpow_ne e0 p
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mul_eq_zero, two_ne_zero, abs_mul_rpow, s0, c0, s1, c1, e0, e1, or_false, not_false_eq_true, true_or, and_true, true_and]
    tauto
  · simp only [mul_eq_zero, two_ne_zero, abs_mul_rpow, s0, c0, s1, c1, e0, e1, or_false, not_false_eq_true, true_or, and_true, true_and]
    tauto
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring

/-- RUBI 4.7.4 #29, with absolute values -/
def rubi04_07_04Rule031TwoSinPowersRewritingRealForm : CalculusRule :=
  { rubi04_07_04Rule031TwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule031TwoSinPowersRewritingRealForm"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.pow (.app1 .abs (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))) (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.pow (.app1 .abs (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))))]
    description := "RUBI 4.7.4 #29, with absolute values" }

/-- The heads `rubi04_07_04Rule031TwoSinPowersRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule031TwoSinPowersRewritingRealForm.heads : List HeadSemantics := []

theorem rubi04_07_04Rule031TwoSinPowersRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule031TwoSinPowersRewritingRealForm.heads rubi04_07_04Rule031TwoSinPowersRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule031TwoSinPowersRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  simp only [rubi04_07_04Rule031TwoSinPowersRewritingRealForm] at hc h0 ⊢
  slope_values [rubi04_07_04Rule031TwoSinPowersRewriting] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
  have h1 : b * c + -1 * a * d = 0 := hc.1
  have b0 : b ≠ 0 := hc.2.1.1
  have h2 : d * b⁻¹ = 2 := hc.2.1.2
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hs : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).sin (c + d * x) = 2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) := fun x => by
    rw [← L.fn.sin_two]
    congr 1
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  simp only [hs, abs_pos, ne_eq, abs_eq_zero, true_and, and_true] at h0 ⊢
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => g * (2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x))) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) (κ := 2 * g) (p := p) (t := t)
    (cS.mul cC) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K * (|f| ^ p)⁻¹, hK.mono fun x ⟨w0, hscale⟩ hF => ?_⟩
  beta_reduce at w0 hscale
  have s0 := left_ne_zero_of_mul w0
  have c0 := right_ne_zero_of_mul w0
  have f0 : f ≠ 0 := by
    rintro rfl
    simp at hF
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) = C at *
  have s1 := abs_rpow_ne s0 p; have c1 := abs_rpow_ne c0 p; have f1 := abs_rpow_ne f0 p
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mul_eq_zero, two_ne_zero, abs_mul_rpow, s0, c0, s1, c1, f0, f1, or_false, not_false_eq_true, true_or, and_true, true_and]
    tauto
  · simp only [mul_eq_zero, two_ne_zero, abs_mul_rpow, s0, c0, s1, c1, f0, f1, or_false, not_false_eq_true, true_or, and_true, true_and]
    tauto
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring

/-- RUBI 4.7.4 #49, with absolute values -/
def rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm : CalculusRule :=
  { rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p")) (.pow (.app1 .abs (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))) (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app1 .abs (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.pow (.app1 .abs (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))))]
    description := "RUBI 4.7.4 #49, with absolute values" }

/-- The heads `rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm.heads : List HeadSemantics := []

theorem rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm.heads rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  simp only [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm] at hc h0 ⊢
  slope_values [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  have h1 : b * c + -1 * a * d = 0 := hc.1
  have b0 : b ≠ 0 := hc.2.1.1
  have h2 : d * b⁻¹ = 2 := hc.2.1.2
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hs : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).sin (c + d * x) = 2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) := fun x => by
    rw [← L.fn.sin_two]
    congr 1
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  simp only [hs, abs_pos, ne_eq, abs_eq_zero, true_and, and_true] at h0 ⊢
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => g * (2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x))) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) (κ := 2 * g) (p := p) (t := t)
    (cS.mul cC) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K * (|e| ^ p)⁻¹ * (|f| ^ p)⁻¹, hK.mono fun x ⟨w0, hscale⟩ hF => ?_⟩
  beta_reduce at w0 hscale
  have s0 := left_ne_zero_of_mul w0
  have c0 := right_ne_zero_of_mul w0
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hF
  have f0 : f ≠ 0 := by
    rintro rfl
    simp at hF
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) = C at *
  have s1 := abs_rpow_ne s0 p; have c1 := abs_rpow_ne c0 p; have e1 := abs_rpow_ne e0 p; have f1 := abs_rpow_ne f0 p
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [mul_eq_zero, two_ne_zero, e0, f0, s0, c0, or_false, false_or,
      not_false_eq_true, true_and, true_or, and_true] using hF.1
  · have he := abs_rpow_ne (mul_ne_zero e0 c0) p
    have hf := abs_rpow_ne (mul_ne_zero f0 s0) p
    simpa only [mul_eq_zero, two_ne_zero, s0, c0, e0, f0, he, hf, or_false, false_or,
      not_false_eq_true, true_and, true_or, and_true] using hF.2
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring

private theorem complex_power_defined_add {E : HeadInterpretation ℂ} {u m p : ℂ}
    (hm : (PowerExtension.complexWithHeads E).powDefined u m)
    (hp : (PowerExtension.complexWithHeads E).powDefined u p) :
    (PowerExtension.complexWithHeads E).powDefined u (m + p) := by
  rcases hm with hm | ⟨hu, k, rfl⟩
  · exact Or.inl hm
  rcases hp with hp | ⟨_, j, rfl⟩
  · exact Or.inl hp
  exact Or.inr ⟨hu, k + j, by push_cast; rfl⟩

private theorem double_angle_logarithmic_derivative {E : HeadInterpretation ℂ} {a b c d x : ℂ}
    (h : b * c + -1 * a * d = 0) (hb : b ≠ 0) (hd : d * b⁻¹ = 2)
    (hs : (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x) ≠ 0)
    (hc : (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x) ≠ 0) :
    (FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * x) * d *
        ((FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * x))⁻¹ =
      -(FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x) * b *
        ((FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x))⁻¹ +
      (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x) * b *
        ((FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x))⁻¹ := by
  have D : d = 2 * b := (mul_inv_eq_iff_eq_mul₀ hb).mp hd
  have A : c + d * x = 2 * (a + b * x) := by
    apply mul_left_cancel₀ hb
    linear_combination h + (a + b * x) * D
  have L := InterpretationLaws.complexWithHeads E
  have hsq := L.fn.sq (a + b * x)
  rw [A, L.fn.sin_two, L.fn.cos_two, D]
  generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x) = S at hs hsq ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x) = C at hc hsq ⊢
  field_simp
  linear_combination -hsq

/-- RUBI 4.7.4 #28, off the branch cuts of the new bases -/
def rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_04Rule030CosPowerTimesSinPowerRewriting with
    id := "integration.rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
    description := "Double-angle rewriting off the cuts of the extracted powers" }

/-- The heads `rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "p")), ((.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))), (.var "p"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions F' rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.result rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts] at hc hF hz ⊢
  slope_values [rubi04_07_04Rule030CosPowerTimesSinPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" = m, env "p" = p at *
  have hG := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hF.2)
  have hC := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hz.1)
  have hS := L.pow.ne_zero _ _ hz.2
  have hl := double_angle_logarithmic_derivative hc.1 hc.2.1.1 hc.2.1.2 hS hC.2
  refine ⟨⟨complex_power_defined_add hF.1 hz.1, hz.2⟩, ⟨⟨hG, hF.2⟩, ⟨hC, hz.1⟩, hS, hz.2⟩, ?_, ?_⟩
  · rw [hl]; ring
  · let U := e * (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x)
    let V := (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x)
    let W := g * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * x)
    have hU : U ≠ 0 := mul_ne_zero hC.1 hC.2
    change W ^ p * (U ^ p * V ^ p)⁻¹ * (U ^ (m + p) * V ^ p) = U ^ m * W ^ p
    simp only [Complex.cpow_add _ _ hU]
    have hV : V ≠ 0 := hS
    field_simp [Complex.cpow_ne_zero_iff, hU, hV]

theorem rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.body rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hcs := L.allConditionsHold_of_conditions_with_heads hcs
  simp only [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts] at hcs
  slope_values [rubi04_07_04Rule030CosPowerTimesSinPowerRewriting] at hcs
  simp only [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  have b0 : env "b" ≠ 0 := by tauto
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "a") (b := env "b") b0).const_mul (c := env "e") (by tauto)).congr fun v => by
      slope_values [evalWithPowers]⟩
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "a") (b := env "b") b0).congr fun v => by
      slope_values [evalWithPowers]⟩

theorem rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.heads rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts.heads]) rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts_holds_of_laws E (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_04Rule030CosPowerTimesSinPowerRewritingAwayFromBranchCuts]))

/-- RUBI 4.7.4 #29, off the branch cuts of the new bases -/
def rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_04Rule031TwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts"
    offCutComplex := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))), (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
    description := "Double-angle rewriting off the cuts of the extracted powers" }

/-- The heads `rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.body F'
      [((.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))), (.var "p")), ((.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.conditions F' rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.result rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts] at hc hF hz ⊢
  slope_values [rubi04_07_04Rule031TwoSinPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
  have hG := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hF.2)
  have hC := L.pow.ne_zero _ _ hz.1
  have hS := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hz.2)
  have hl := double_angle_logarithmic_derivative hc.1 hc.2.1.1 hc.2.1.2 hS.2 hC
  refine ⟨⟨hz.1, complex_power_defined_add hF.1 hz.2⟩, ⟨⟨hG, hF.2⟩, ⟨hC, hz.1⟩, hS, hz.2⟩, ?_, ?_⟩
  · rw [hl]; ring
  · let U := (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x)
    let V := f * (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x)
    let W := g * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * x)
    have hV : V ≠ 0 := mul_ne_zero hS.1 hS.2
    change W ^ p * (U ^ p * V ^ p)⁻¹ * (U ^ p * V ^ (n + p)) = V ^ n * W ^ p
    simp only [Complex.cpow_add _ _ hV]
    have hU : U ≠ 0 := hC
    field_simp [Complex.cpow_ne_zero_iff, hU, hV]

theorem rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.body rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hcs := L.allConditionsHold_of_conditions_with_heads hcs
  simp only [rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts] at hcs
  slope_values [rubi04_07_04Rule031TwoSinPowersRewriting] at hcs
  simp only [rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  have b0 : env "b" ≠ 0 := by tauto
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], (hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "a") (b := env "b") b0).congr fun v => by
      slope_values [evalWithPowers]⟩
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "a") (b := env "b") b0).const_mul (c := env "f") (by tauto)).congr fun v => by
      slope_values [evalWithPowers]⟩

theorem rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.heads rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts.heads]) rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts_holds_of_laws E (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_04Rule031TwoSinPowersRewritingAwayFromBranchCuts]))

/-- RUBI 4.7.4 #49, off the branch cuts of the new bases -/
def rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
    description := "Double-angle rewriting off the cuts of the extracted powers" }

/-- The heads `rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "p")), ((.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.conditions F' rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.result rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts] at hc hF hz ⊢
  slope_values [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  have hG := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hF.2)
  have hC := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hz.1)
  have hS := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hz.2)
  have hl := double_angle_logarithmic_derivative hc.1 hc.2.1.1 hc.2.1.2 hS.2 hC.2
  refine ⟨⟨complex_power_defined_add hF.1.1 hz.1, complex_power_defined_add hF.1.2 hz.2⟩, ⟨⟨hG, hF.2⟩, ⟨hC, hz.1⟩, hS, hz.2⟩, ?_, ?_⟩
  · rw [hl]; ring
  · let U := e * (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x)
    let V := f * (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x)
    let W := g * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * x)
    have hU : U ≠ 0 := mul_ne_zero hC.1 hC.2
    have hV : V ≠ 0 := mul_ne_zero hS.1 hS.2
    change W ^ p * (U ^ p * V ^ p)⁻¹ * (U ^ (m + p) * V ^ (n + p)) = U ^ m * V ^ n * W ^ p
    simp only [Complex.cpow_add _ _ hU, Complex.cpow_add _ _ hV]
    field_simp [Complex.cpow_ne_zero_iff, hU, hV]

theorem rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.body rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hcs := L.allConditionsHold_of_conditions_with_heads hcs
  simp only [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts] at hcs
  slope_values [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting] at hcs
  simp only [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  have b0 : env "b" ≠ 0 := by tauto
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "a") (b := env "b") b0).const_mul (c := env "e") (by tauto)).congr fun v => by
      slope_values [evalWithPowers]⟩
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "a") (b := env "b") b0).const_mul (c := env "f") (by tauto)).congr fun v => by
      slope_values [evalWithPowers]⟩

theorem rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.heads rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.heads]) rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_holds_of_laws E (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts]))

end OSR.Rubi
