module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "f")) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "d")) (.int 0)]
  priority := 10616
  description := "RUBI 4.7.9 #76"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:76" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#76"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting_holds_real_integer_exponents : rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.conditions rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.body rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.result rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hc2 : ∀ w : ℝ, Real.cos (2 * env "d" + 2 * env "e" * w) = 2 * Real.cos (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cos_two_mul]
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting, Defined, eval, FieldInterpretation.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * w)
    generalize Real.sin (env "d" + env "e" * w) = S at *
    generalize Real.cos (env "d" + env "e" * w) = C at *
    have hSUB : C ^ 2 = 1 - S ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := hw
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "c" + env "b" * ((1 - S ^ 2) / S ^ 2) = (env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1)) / (2 * (S ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    exact ⟨hf, hN⟩
  · exact Eventually.of_forall fun w => by simp [rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting.result) = fun w => 2 * Φ "I1" w := by
      funext w; simp [rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    have ht := hF.self_of_nhds
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rubi04_07_09Rule076LinearPowerTimesCscSquaredOverQuadraticBinomialInCotRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    have hSUB : C ^ 2 = 1 - S ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := ht
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "c" + env "b" * ((1 - S ^ 2) / S ^ 2) = (env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1)) / (2 * (S ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    rw [key]
    field_simp

theorem rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting_holds_real_integer_exponents : rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.conditions rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.body rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.result rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hc2 : ∀ w : ℝ, Real.cos (2 * env "d" + 2 * env "e" * w) = 2 * Real.cos (env "d" + env "e" * w) ^ 2 - 1 := by
    intro w; rw [show 2 * env "d" + 2 * env "e" * w = 2 * (env "d" + env "e" * w) by ring, Real.cos_two_mul]
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting, Defined, eval, FieldInterpretation.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * w)
    generalize Real.sin (env "d" + env "e" * w) = S at *
    generalize Real.cos (env "d" + env "e" * w) = C at *
    have hSUB : C ^ 2 = 1 - S ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := hw
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "c" + env "b" * ((1 - S ^ 2) / S ^ 2) + env "a" * (S ^ 2)⁻¹ = (2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1)) / (2 * (S ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : 2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    exact ⟨hf, hN⟩
  · exact Eventually.of_forall fun w => by simp [rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.integrals.map (·.1)) Φ "x" w) rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting.result) = fun w => 2 * Φ "I1" w := by
      funext w; simp [rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    have ht := hF.self_of_nhds
    refine (hΦ.const_mul 2).congr_deriv ?_
    simp [rubi04_07_09Rule077LinearPowerTimesCscSquaredOverSumOfCotAndCscRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hc2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at ht ⊢
    have hSC := Real.sin_sq_add_cos_sq (env "d" + env "e" * t)
    generalize Real.sin (env "d" + env "e" * t) = S at *
    generalize Real.cos (env "d" + env "e" * t) = C at *
    have hSUB : C ^ 2 = 1 - S ^ 2 := by linarith
    obtain ⟨⟨hf, hZ⟩, -, hX⟩ := ht
    simp only [div_pow, hSUB] at hX ⊢
    have hZ2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hZ
    have key : env "c" + env "b" * ((1 - S ^ 2) / S ^ 2) + env "a" * (S ^ 2)⁻¹ = (2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1)) / (2 * (S ^ 2)) := by field_simp; ring
    rw [key] at hX
    have hN : 2 * env "a" + env "b" + env "c" + (env "b" + -env "c") * (2 * (1 - S ^ 2) - 1) ≠ 0 := by intro h; apply hX; rw [h, zero_div]
    rw [key]
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.conditions rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.body
    rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.result rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.body →
      env "a" + env "b" * Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.result) = fun w => -(env "B") * (env "e" + env "f" * w) *
            Real.cos (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Real.sin (env "c" + env "d" * w))⁻¹) + env "B" * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hZ := (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)
    have hY :=
        (((Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Real.sin (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Real.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

theorem rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.conditions rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.body
    rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.result rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have had := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at had
  have hrel : env "a" * env "A" - env "b" * env "B" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, sub_eq_add_neg] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.body →
      env "a" + env "b" * Complex.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate.result) = fun w => -(env "B") * (env "e" + env "f" * w) *
            Complex.cos (env "c" + env "d" * w) *
            ((env "a")⁻¹ * (env "d")⁻¹ *
            (env "a" + env "b" * Complex.sin (env "c" + env "d" * w))⁻¹) + env "B" * env "f" *
            ((env "a")⁻¹ * (env "d")⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hU := hasDerivAt_const_add_mul_variable (env "e") (env "f") t
    have hZ := (Complex.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)
    have hY :=
        (((Complex.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "c") (env "d") t)).const_mul (env "b")).const_add (env "a")
    have hYi := hY.inv h0
    refine ((((hU.const_mul _).mul hZ).mul (hYi.const_mul _)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hP := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    generalize hE : env "a" + env "b" * Complex.sin (env "c" + env "d" * t) = Dz at h0 ⊢
    field_simp
    rw [← hE]
    generalize Complex.sin (env "c" + env "d" * t) = S at hP ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hP ⊢
    linear_combination (env "B"*env "b"*env "d"*env "e" + env "B"*env "b"*env "d"*env "f"*t) * hP +
        (-env "d"*env "e" - env "d"*env "f"*t) * hrel

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction_holds_complex_integer_exponents : rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction, rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction_holds_real_integer_exponents : rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction, rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_09Rule078LinearTimesLinearInSinOverSquareOfLinearInSinReductionNondegenerate_holds_real_integer_exponents
