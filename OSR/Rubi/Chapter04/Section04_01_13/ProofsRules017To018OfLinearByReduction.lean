module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_13.Lemmas.Provenance
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules001To028
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d + e x) sin(a + b x + c x^2), when 2 c ≠ 0 -/
def rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9121
  description := "∫ (d + e x) sin(a + b x + c x^2), when 2 c ≠ 0"
  provenance := Section04_01_13.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:17" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#17"

/-- ∫ (d + e x) cos(a + b x + c x^2), when 2 c ≠ 0 -/
def rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 9122
  description := "∫ (d + e x) cos(a + b x + c x^2), when 2 c ≠ 0"
  provenance := Section04_01_13.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n:18" "4 Trig functions/4.1 Sine/4.1.13 (d+e x)^m sin(a+b x+c x^2)^n.m#18"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.conditions rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.body rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.result rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;>
    first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto
  · simp only [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hQd : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2) (env "b" * 1 + env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (((hasDerivAt_id' t).const_mul _).const_add _).add ((hasDerivAt_pow 2 t).const_mul _)
    have hT := HasDerivAt.comp t (hcs _) hQd
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.result) =
        fun w => (((((-1) * env "e") * I.cos ((env "a" + (env "b" * w)) + (env "c" * w ^ 2))) * (2 * env "c")⁻¹) + (((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")) * (2 * env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hT.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring)

theorem rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.conditions rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.body rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.result rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢ <;>
    first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto
  · simp only [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw
    try casesm* _ ∧ _
    have hQd : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2) (env "b" * 1 + env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (((hasDerivAt_id' t).const_mul _).const_add _).add ((hasDerivAt_pow 2 t).const_mul _)
    have hT := HasDerivAt.comp t (hs _) hQd
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.result) =
        fun w => (((env "e" * I.sin ((env "a" + (env "b" * w)) + (env "c" * w ^ 2))) * (2 * env "c")⁻¹) + (((((2 * env "c") * env "d") + (((-1) * env "b") * env "e")) * (2 * env "c")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hT.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    first | (field_simp; ring)

theorem rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.Holds .real := rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate.Holds .complex := rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin Complex.hasDerivAt_cos

theorem rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_real_integer_exponents : rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.Holds .real := rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate.Holds .complex := rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction_holds_complex_integer_exponents : rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction_holds_real_integer_exponents : rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule018LinearTimesCosOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule018LinearTimesCosOfQuadraticReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction_holds_complex_integer_exponents : rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction_holds_real_integer_exponents : rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_01_13Rule017LinearTimesSinOfQuadraticReduction, Toolkit.twoCTimesDMinusBTimesE, Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_13Rule017LinearTimesSinOfQuadraticReductionNondegenerate_holds_real_integer_exponents
