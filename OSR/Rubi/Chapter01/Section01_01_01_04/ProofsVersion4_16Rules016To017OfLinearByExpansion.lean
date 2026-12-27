module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules015To019OfLinearByExpansion
import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9501
  description := "RUBI 1.1.1.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:16" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.conditions rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body
    rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body →
      (q < 0 → env "e" + env "f" * w ≠ 0) ∧ env "a" + env "b" * w ≠ 0 ∧ env "c" + env "d" *
          w ≠ 0 := by
    intro w h
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp] at *
    try tauto
  · simp only [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result) = fun w => (env "b" * env "g" - env "a" * env "h") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * env "g" - env "c" * env "h") * (env "b" * env "c" - env "a" * env "d")⁻¹ *
            Φ "I2" w := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨-, hA0, hC0⟩ := h0
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "e" + env "f" * t) ^ q = Q
    field_simp
    ring

theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.conditions rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body
    rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp] at h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body →
      (q < 0 → env "e" + env "f" * w ≠ 0) ∧ env "a" + env "b" * w ≠ 0 ∧ env "c" + env "d" *
          w ≠ 0 := by
    intro w h
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, Toolkit.intValue_complex_neg_one] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp] at *
    try tauto
  · simp only [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result) = fun w => (env "b" * env "g" - env "a" * env "h") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * env "g" - env "c" * env "h") * (env "b" * env "c" - env "a" * env "d")⁻¹ *
            Φ "I2" w := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨-, hA0, hC0⟩ := h0
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "e" + env "f" * t) ^ q = Q
    field_simp
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (c + d x)^n (e + f x)^p (g + h x)/(a + b x), split, when b ≠ 0 -/
def rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))), ("I2", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "n", "p"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 9101
  description := "∫ (c + d x)^n (e + f x)^p (g + h x)/(a + b x), split, when b ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:17" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.conditions rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.body rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.result rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, hk_n, hk_p] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, hN0] at hw ⊢
    first | done | exact hw | tauto
  · simp only [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.result) =
        fun w => (((env "h" * (env "b")⁻¹) * Φ "I1" w) + ((((env "b" * env "g") + (((-1) * env "a") * env "h")) * (env "b")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p]
    first | (field_simp; ring)

theorem rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.Holds .real := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.Holds .complex := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule003TwoLinearPowersTimesTwoLinearsReduction _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansion
  _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule010ThreeLinearPowersTimesLinearReduction _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule008ThreeLinearPowersTimesLinearReduction
  _root_.OSR.Rubi.rubi01_01_01_04Version4_16Rule004TwoLinearPowersTimesTwoLinearsReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #16: `(g + h x) / ((a + b x) (c + d x))` in partial fractions. -/
theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.conditions
      rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body
      rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hE, hD⟩ := hF
  have hAC (x : 𝕜) (h : (a + b * x ≠ 0 ∧ c + d * x ≠ 0) ∨
      P.powDefined ((a + b * x) * (c + d * x)) (-1)) : a + b * x ≠ 0 ∧ c + d * x ≠ 0 :=
    h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC t hD.self_of_nhds
  refine ⟨⟨⟨hE, hD.mono fun x h => Or.inl (hAC x h).1⟩, hE, hD.mono fun x h =>
    Or.inl (hAC x h).2⟩, fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize hs : b * c + -(a * d) = s at *
  generalize hz : a + b * t = z at hA0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hs hz hw
  ring

theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Version4_16Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_complex_integer_exponents : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_complex : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion]) (by simp)
    rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_real : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion]) (by simp)
    rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_real_integer_exponents : rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real_integer_exponents
