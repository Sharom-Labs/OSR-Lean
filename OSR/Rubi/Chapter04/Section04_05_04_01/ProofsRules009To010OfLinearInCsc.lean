module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "A", "B", "C"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13768
  description := "RUBI 4.5.4.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):10" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#10"

/-- integration.rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.var "a")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "A")) (.var "C"))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "C")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))]
  independent := ["a", "b", "e", "f", "A", "C"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)]
  priority := 13713
  description := "RUBI 4.5.4.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):9" "4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m#9"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.conditions rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.body
    rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.result rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc] at h
    tauto
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, (hD w hw).1]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, (hD w hw).1, (hD w hw).2]
  · filter_upwards with w
    simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "e" + env "f" * t))⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, RealFunctions.csc]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "A" * env "b" +
        (env "b" * env "B" - env "a" * env "C") * (Real.sin (env "e" + env "f" * t))⁻¹) *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.result) =
        fun w => env "C" * (env "b")⁻¹ * Φ "I1" w + (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate.body =
        (env "A" + env "B" * (Real.sin (env "e" + env "f" * t))⁻¹ + env "C" *
            ((Real.sin (env "e" + env "f" * t))⁻¹) ^ 2) *
          (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "e" + env "f" * t) = S at hs0 hq0 ⊢
    rw [show env "a" + env "b" * S⁻¹ = (env "a" * S + env "b") / S by field_simp] at hq0 ⊢
    have hq1 : env "a" * S + env "b" ≠ 0 := by
      intro h0; apply hq0; rw [h0, zero_div]
    generalize hE : env "a" * S + env "b" = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
    rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)) (by simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body →
      Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result) = fun w => -(env "b") * env "C" *
            (Real.sin (env "e" + env "f" * w))⁻¹ *
            (Real.cos (env "e" + env "f" * w) / Real.sin (env "e" + env "f" * w)) *
            (2 * env "f")⁻¹ + 2⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc, Real.cot_eq_cos_div_sin,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hC := (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hSi := hS.inv h0
    have hCot := hC.div hS h0
    refine ((((hSi.const_mul _).mul hCot).mul_const _).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two, RealFunctions.csc, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize Real.sin (env "e" + env "f" * t) = S at hP h0 ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (2*env "C"*env "b") * hP

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansion, rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_04_01Rule010QuadraticInCscOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction_holds_real_integer_exponents : rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "f")) (.int 0))]
    (by simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule009LinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents
