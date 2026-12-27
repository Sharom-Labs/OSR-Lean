module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To017OfTwoPowersOfSinOrCos
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "p")) (.pow (.pow (.var "e") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .int (.var "p"),
    .ne (.pow (.var "e") (.var "p")) (.int 0)]
  priority := 12912
  description := "RUBI 4.7.4 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:6" "4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n.m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_real_integer_exponents : rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.conditions rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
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
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hW0 : (l < 0 → env "e" ≠ 0) ∧ env "e" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "e") (.var "p")) (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] at h
    tauto
  obtain ⟨hle, hel⟩ := hW0
  have emp : intValue? (env "m" + env "p") = some (m + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkm, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body →
      (m < 0 → env "e" * Real.cos (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Real.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hCw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Real.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Real.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (m + l < 0 → env "e" * Real.cos (env "a" + env "b" * w) ≠ 0) ∧
        (l < 0 → Real.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (show m < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hCw h1
        · exact mul_ne_zero (hle h1) (hc0 h1)
      · exact hs0 h
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, FieldInterpretation.real, hkp, emp]
    tauto
  · filter_upwards with w
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp] at *
    tauto
  · simp only [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * Real.cos (env "a" + env "b" * t)) ^ (m + l) *
        (Real.sin (env "a" + env "b" * t)) ^ l) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkp, emp]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result) = fun w => (2 : ℝ) ^ l * (env "e" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body =
        (env "e" * Real.cos (env "a" + env "b" * t)) ^ m *
        (Real.sin (env "c" + env "d" * t)) ^ l := by
      simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hC0, hZ0⟩ := hD t hF.self_of_nhds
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
    rw [eC, hZ t]
    simp only [mul_zpow]
    field_simp

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.conditions rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hrel : env "b" * env "c" - env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hdb : env "d" * (env "b")⁻¹ = 2 := by
    have h := hc (.eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2))
      (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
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
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkp] at h
  have hW0 : (l < 0 → env "e" ≠ 0) ∧ env "e" ^ l ≠ 0 := by
    have h := hc (.ne (.pow (.var "e") (.var "p")) (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] at h
    tauto
  obtain ⟨hle, hel⟩ := hW0
  have emp : intValue? (env "m" + env "p") = some (m + l) :=
    (intValue?_eq_some_iff _ _).2 (by
      rw [(intValue?_eq_some_iff _ _).1 hkm, (intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body →
      (m < 0 → env "e" * Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
      (l < 0 → Complex.sin (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkp] at h
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hCw, hZw⟩ := hD w hw
    have hc0 : l < 0 → Complex.cos (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have hs0 : l < 0 → Complex.sin (env "a" + env "b" * w) ≠ 0 :=
      fun hl h0 => hZw hl (by rw [hZ w, h0]; ring)
    have goal : (m + l < 0 → env "e" * Complex.cos (env "a" + env "b" * w) ≠ 0) ∧
        (l < 0 → Complex.sin (env "a" + env "b" * w) ≠ 0) := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases (show m < 0 ∨ l < 0 by omega) with h1 | h1
        · exact hCw h1
        · exact mul_ne_zero (hle h1) (hc0 h1)
      · exact hs0 h
    simp only [ne_eq, mul_eq_zero, not_or] at goal
    simp [Defined, eval, FieldInterpretation.complex, hkp, emp]
    tauto
  · filter_upwards with w
    simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp] at *
    tauto
  · simp only [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * Complex.cos (env "a" + env "b" * t)) ^ (m + l) *
        (Complex.sin (env "a" + env "b" * t)) ^ l) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkp, emp]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result) = fun w => (2 : ℂ) ^ l * (env "e" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body =
        (env "e" * Complex.cos (env "a" + env "b" * t)) ^ m *
        (Complex.sin (env "c" + env "d" * t)) ^ l := by
      simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkm, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    obtain ⟨hC0, hZ0⟩ := hD t hF.self_of_nhds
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
    rw [eC, hZ t]
    simp only [mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #6: a double angle, with an integer power of `sin (c + d x)`. -/
theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.conditions
      rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.body rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.result
      rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, ⟨k, hk⟩, he, hep⟩ := hcs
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * x)) k :=
    hb2.mono fun x h => K.int_defined _ k (by have := K.ne_zero _ _ h; grind)
  refine ⟨⟨hb1.mono fun x h => K.shift_defined _ _ k h, hd1⟩, fun Φ h1 =>
    ⟨⟨K.int_defined _ _ two_ne_zero, he, Or.inl hep⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_int _ _ _ hb10]
  simp only [K.pow_int, mul_zpow] at *
  field_simp

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_real : rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_off_all_cuts : rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting_holds_complex_integer_exponents : rubi04_07_04Rule006CosPowerTimesSinPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting, rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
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
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting_holds_complex : rubi04_07_04Rule006CosPowerTimesSinPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting, rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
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
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting_holds_real : rubi04_07_04Rule006CosPowerTimesSinPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting, rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_07_04Rule006CosPowerTimesSinPowerRewriting_holds_real_integer_exponents : rubi04_07_04Rule006CosPowerTimesSinPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting, rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_04Rule006CosPowerTimesSinPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingNondegenerate_holds_real_integer_exponents
