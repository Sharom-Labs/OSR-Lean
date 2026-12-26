module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.var "x")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "A", "B"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13030
  description := "RUBI 4.1.7 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:3" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#3"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.conditions rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.body
    rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.body →
      env "a" + env "b" * Real.sin (env "e" + env "f" * w) ^ 2 ≠ 0 := by
    intro w h
    simpa [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] using h
  have hq0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] using hD w hw
  · filter_upwards with w
    simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "a" + env "b" * Real.sin (env "e" + env "f" * t) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.result) =
        fun w => env "B" * w * (env "b")⁻¹ +
          (env "A" * env "b" - env "a" * env "B") * (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.body =
        (env "A" + env "B" * Real.sin (env "e" + env "f" * t) ^ 2) *
          (env "a" + env "b" * Real.sin (env "e" + env "f" * t) ^ 2)⁻¹ := by
      simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hq0 ⊢
    generalize hE : env "a" + env "b" * S ^ 2 = D at hq0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.conditions rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.body
    rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.result rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.body →
      env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ^ 2 ≠ 0 := by
    intro w h
    simpa [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] using h
  have hq0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] using hD w hw
  · filter_upwards with w
    simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hb]
  · simp only [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.result) =
        fun w => env "B" * w * (env "b")⁻¹ +
          (env "A" * env "b" - env "a" * env "B") * (env "b")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate.body =
        (env "A" + env "B" * Complex.sin (env "e" + env "f" * t) ^ 2) *
          (env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ^ 2)⁻¹ := by
      simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    generalize Complex.sin (env "e" + env "f" * t) = S at hq0 ⊢
    generalize hE : env "a" + env "b" * S ^ 2 = D at hq0 ⊢
    field_simp
    rw [← hE]
    ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReduction_holds_complex_integer_exponents : rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReduction, rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate]) (by simp)
    rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReduction_holds_real_integer_exponents : rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReduction, rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate]) (by simp)
    rubi04_01_07Rule003QuadraticBinomialInSinOverQuadraticBinomialInSinReductionNondegenerate_holds_real_integer_exponents
