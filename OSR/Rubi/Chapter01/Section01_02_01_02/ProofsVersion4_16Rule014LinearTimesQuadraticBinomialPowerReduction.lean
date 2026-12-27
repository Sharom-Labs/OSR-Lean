module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (d + e x) (a + c x^2)^p, when 2 c (p + 1) ≠ 0 -/
def rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.var "d") (.var "I1")))
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))]
  independent := ["a", "c", "d", "e", "p"]
  conditions := [.ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9114
  description := "∫ (d + e x) (a + c x^2)^p, when 2 c (p + 1) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#14"

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1] at hw ⊢ <;>
    first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto
  · simp only [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1] at hw
    have hQ0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left; tauto
      · right; omega
    have hQ1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hQ0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hQd : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      ((hasDerivAt_pow 2 t).const_mul _).const_add _
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hQ1) hQd
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.result) =
        fun w => (((env "e" * (env "a" + (env "c" * w ^ 2)) ^ (k + 1)) * ((2 * env "c") * (env "p" + 1))⁻¹) + (env "d" * Φ "I1" w)) := by
      funext w
      simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine (((hQp.const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    try rw [Toolkit.zpow_add_one_of _ _ hQ0]
    simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_p, e_p1]
    simp only [h_p] at *
    push_cast
    first | (field_simp; ring)

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- #14: a linear factor times a power of a binomial quadratic. -/
theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hQ
  simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hQ ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hc, hp⟩ := hcs
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_add_mul_sq a c t)).const_mul
    (e * (2 * c * (p + 1))⁻¹)).add (hΦ.const_mul d)
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  have hk := mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp)
  generalize (2 * c * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  clear * - hk
  grind

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real :
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts :
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex :
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "p") (.int (-1))) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h1 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReduction, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule014LinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents
