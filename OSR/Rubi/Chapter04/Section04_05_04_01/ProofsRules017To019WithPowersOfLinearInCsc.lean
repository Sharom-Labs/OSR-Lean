module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.result rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> tauto
  · simp only [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (1)).add (hΦ2.const_mul (env "C")))
    convert hD using 1
    · funext v
      simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_05_04_01Rule018QuadraticInCscOverSqrtOfLinearInCscExpansion, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

theorem rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.result rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> tauto
  · simp only [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (1)).add (hΦ2.const_mul (env "C")))
    convert hD using 1
    · funext v
      simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi04_05_04_01Rule019QuadraticBinomialInCscOverSqrtOfLinearInCscExpansion, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

end

section
open OSR OSR.Calculus

/-- `rubi4541r17` with the conditions `f ≠ 0` and `m + 1 ≠ 0`. -/
def rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction with
    id := rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .gt (.app2 .mul (.int 2) (.var "m")) (.int 0)] ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.var "m") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.1 #17: lowering `m` by 1. -/
theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.conditions
      rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.body
        rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.result
      rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate, rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m / (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + (-1)) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .add (.var "m") (.int 1)) (.int 0))]
    (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate) rfl [(.ne (.app2 .add (.var "m") (.int 1)) (.int 0))]
    (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction, rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h1 := h (.gt (.app2 .mul (.int 2) (.var "m")) (.int 0)) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_04_01Rule017PowerOfLinearInCscTimesQuadraticBinomialInCscReductionNondegenerate_holds_real.off_all_cuts_real
